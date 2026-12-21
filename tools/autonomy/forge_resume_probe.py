"""Read-only replay of pinned production Forge ledgers under the next bounded quota.

Never writes an input snapshot or uses it as executable code.
Run from the trusted repository root with python -m tools.autonomy.forge_resume_probe.
"""
from __future__ import annotations

import argparse
import json
import tempfile
from pathlib import Path
from unittest.mock import patch

from tools.autonomy import generic_forge as gf
from tools.autonomy import meta_forge as mf
from tools.autonomy import forge_promotion as promotion

SLOT = "2026-11-30T00:00Z"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generic", type=Path, required=True)
    parser.add_argument("--meta", type=Path, required=True)
    parser.add_argument("--head", required=True)
    args = parser.parse_args()
    before_g, before_m = args.generic.read_bytes(), args.meta.read_bytes()
    g, m = gf.read(args.generic), mf.load(args.meta)
    gf.require(len(g["receipts"]) == 96 and len(m["rules"]) == 64,
               "unexpected pinned snapshot sizes")
    promotion.validate_inputs(g, m)
    with patch.object(gf, "MAX_RECORDS", 96), patch.object(mf, "MAX_HISTORY", 64):
        assert gf.plan(g, SLOT, args.head)["reason"] == "SAFETY_BUDGET_REACHED"
        assert mf.plan(m, SLOT, args.head)["reason"] == "VERIFIED_RULE_LIMIT"
    assert gf.MAX_RECORDS == 128 and mf.MAX_HISTORY == 96

    # Separate shadow writes: no production state or credentials.
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        p = mf.prepare(args.meta, SLOT, args.head, root / "proposal")
        print("meta_shadow_plan", json.dumps(p, sort_keys=True), flush=True)
        assert p["candidate"], "quota increase insufficient: meta frontier exhausted"
        next_m = mf.receipt(args.meta, args.head, root / "proposal",
                            root / "meta-next.json")
        assert len(next_m["rules"]) == 65 and next_m["rules"][:-1] == m["rules"]
        assert mf.load(root / "meta-next.json") == next_m
        mf.validate_state(next_m)

        q = promotion.plan(g, next_m, SLOT, args.head)
        print("generic_shadow_plan", json.dumps(q, sort_keys=True), flush=True)
        assert q["candidate"], "quota increase insufficient: generic frontier exhausted"
        next_g = promotion.accept(g, next_m, q, args.head)
        assert len(next_g["receipts"]) == 97 and next_g["receipts"][:-1] == g["receipts"]
        gf.save(root / "generic-next.json", next_g)
        assert gf.read(root / "generic-next.json") == next_g
        promotion.validate_inputs(next_g, next_m)
        print(json.dumps({"meta_rules": len(next_m["rules"]),
                          "generic_receipts": len(next_g["receipts"]),
                          "meta_bytes": (root / "meta-next.json").stat().st_size,
                          "generic_bytes": (root / "generic-next.json").stat().st_size,
                          "meta_id": next_m["rules"][-1]["id"],
                          "generic_id": next_g["receipts"][-1]["id"],
                          "route": q["route"]}, sort_keys=True), flush=True)
    assert args.generic.read_bytes() == before_g
    assert args.meta.read_bytes() == before_m
    print("PASS exact-prefix preservation, one independent append per engine, unchanged input snapshots")


if __name__ == "__main__":
    main()
