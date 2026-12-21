"""Replayable saturation research loop, separate from production Lean receipts.

The root is the exact reviewed six-generation prefix plus the *proposed*
rank-255 collapse. Child certificates are classical, not Lean proofs.
No input data is executable; all output goes to a fresh local directory.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
from functools import lru_cache
import json
from pathlib import Path
import re

from tools.autonomy import forge_rule_composition as comp
from tools.autonomy import forge_rule_search as rules
from tools.autonomy import forge_tower as tower
from tools.autonomy import forge_lean_evolution as evo
from tools.autonomy import semantic_forge as sf
from tools.autonomy import generic_forge as gf

ROOT = Path("tests/fixtures")
EVO = ROOT / "forge_monoid_evolution6.json"
SEM = ROOT / "forge_monoid_semantic4.json"
SCHEMA = 1
MAX_BITS = 1025
MAX_CYCLES = comp.MAX_LENGTH
MAX_BYTES = 1_000_000
SCOPE = "shadow_classical_saturation_not_production_admission"


def require(ok, why):
    if not ok:
        raise ValueError(why)


def load(path):
    require(path.is_file() and not path.is_symlink(), "expected ordinary JSON")
    require(path.stat().st_size <= MAX_BYTES, "shadow ledger exceeds byte budget")
    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=gf.unique_json)


def save(path, obj):
    data = (json.dumps(obj, sort_keys=True, indent=2) + "\n").encode()
    require(len(data) <= MAX_BYTES and not path.exists(), "output byte or freshness limit")
    path.write_bytes(data)


def slot_now():
    t = datetime.now(timezone.utc)
    return t.replace(hour=t.hour // 6 * 6, minute=0, second=0, microsecond=0).strftime("%Y-%m-%dT%H:%MZ")


def check_slot(slot):
    require(type(slot) is str and re.fullmatch(r"\d{4}-\d{2}-\d{2}T(?:00|06|12|18):00Z", slot), "invalid six-hour slot")
    require(datetime.strptime(slot, "%Y-%m-%dT%H:%MZ").strftime("%Y-%m-%dT%H:%MZ") == slot, "invalid date")


def check_source(head):
    require(type(head) is str and re.fullmatch(r"[0-9a-f]{40}", head), "exact source SHA required")


def empty():
    return {"schema": SCHEMA, "scope": SCOPE, "root": None, "cycles": []}


def actual_root(live_evo, live_sem, out):
    pinned_e = evo.read_history(EVO)
    pinned_s = sf.validate_state(sf.read(SEM))
    current_e = evo.read_history(live_evo)
    current_s = sf.validate_state(sf.read(live_sem))
    require(len(pinned_e["receipts"]) == 6 and len(pinned_s["receipts"]) == 4, "reviewed root size drift")
    require(current_e["receipts"][:6] == pinned_e["receipts"], "live evolution is not an extension of reviewed root")
    require(current_s["receipts"][:4] == pinned_s["receipts"], "live semantics is not an extension of reviewed root")
    root = tower.root_forge(EVO, SEM, out, False)
    return root, {"live_evolution_receipts": len(current_e["receipts"]),
                  "live_semantic_receipts": len(current_s["receipts"]),
                  "reviewed_prefix": [6, 4]}


@lru_cache(maxsize=MAX_CYCLES)
def library(depth):
    # Retain exact old representatives; all derivations are reconstructed.
    return comp.synthesize(depth, library(depth - 1) if depth > 1 else None)


def step(root, previous, slot, head):
    check_slot(slot)
    check_source(head)
    depth = len(previous) + 1
    require(1 <= depth <= MAX_CYCLES, "cycle limit")
    if previous:
        require(slot > previous[-1]["slot"], "slot must advance")
    lib = library(depth)
    layer = lib["layers"][-1]
    require(layer["new"] == comp.expected_layer(depth), "normal-form layer mismatch")
    n = previous[-1]["n"] if previous else root["n"]
    # Select only a new minimum-length macro containing a product. Never
    # inflate the cardinality with point-only moves when the power budget ends.
    offered = {**lib, "rows": [row for row in lib["rows"]
                             if row["length"] == depth and
                             any(letter != "point" for letter in row["word"])]}
    chosen, eligible = comp.select({"n": n}, offered, MAX_BITS)
    N = chosen["sizes"][-1] if chosen else n
    require(N.bit_length() <= MAX_BITS, "size budget drift")
    if chosen:
        require(N > n and all(x < y for x, y in zip(chosen["sizes"], chosen["sizes"][1:])),
                "non-growing macro")
    payload = {"cycle": depth, "slot": slot, "source_sha": head,
               "library_depth": depth, "library_count": len(lib["rows"]),
               "library_sha256": rules.digest(lib), "new_macros": layer["new"],
               "eligible_product_macros": eligible,
               "n": N, "selected": chosen,
               "status": "SHADOW_PRODUCT_EXTENSION" if chosen else "LIBRARY_ONLY_SIZE_BUDGET",
               "scope": SCOPE}
    return rules.chain(payload, previous[-1]["chain_sha256"] if previous else rules.ZERO)


def replay(root, prior):
    require(type(prior) is dict and set(prior) == set(empty()) and
            prior["schema"] == SCHEMA and prior["scope"] == SCOPE, "bad ledger schema")
    rows = prior["cycles"]
    require(type(rows) is list and len(rows) <= MAX_CYCLES, "invalid cycle list")
    require((prior["root"] == root) if rows else (prior == empty()), "root or empty ledger mismatch")
    rebuilt = []
    for row in rows:
        require(type(row) is dict and "slot" in row and "source_sha" in row, "invalid row")
        expected = step(root, rebuilt, row["slot"], row["source_sha"])
        require(row == expected, "historical replay mismatch")
        rebuilt.append(expected)
    return rebuilt


def advance(root, prior, slot, head):
    check_slot(slot)
    check_source(head)
    rows = replay(root, prior)
    require(not rows or slot >= rows[-1]["slot"], "clock moved backwards")
    if rows and slot == rows[-1]["slot"]:
        return prior, "ALREADY_RECORDED_SLOT"
    if len(rows) == MAX_CYCLES:
        return prior, "REVIEWED_LIBRARY_DEPTH_LIMIT"
    row = step(root, rows, slot, head)
    return {"schema": SCHEMA, "scope": SCOPE, "root": root, "cycles": rows + [row]}, "APPEND_SHADOW_CYCLE"


def selftest():
    root = tower.root_model()
    head = "1" * 40
    a, status = advance(root, empty(), "2026-11-30T00:00Z", head)
    assert status == "APPEND_SHADOW_CYCLE" and a["cycles"][0]["library_count"] == 3
    again, status = advance(root, a, "2026-11-30T00:00Z", head)
    assert again == a and status == "ALREADY_RECORDED_SLOT"
    b, status = advance(root, a, "2026-11-30T06:00Z", head)
    assert status == "APPEND_SHADOW_CYCLE" and b["cycles"][:1] == a["cycles"]
    assert b["cycles"][-1]["library_count"] == 11
    assert replay(root, b) == b["cycles"]
    bad = json.loads(json.dumps(b))
    bad["cycles"][0]["n"] += 1
    try:
        replay(root, bad)
    except ValueError:
        pass
    else:
        raise AssertionError("tamper not rejected")
    c = b
    for i, t in enumerate(("2026-11-30T12:00Z", "2026-11-30T18:00Z",
                           "2026-12-01T00:00Z", "2026-12-01T06:00Z"), 3):
        c, status = advance(root, c, t, head)
        assert status == "APPEND_SHADOW_CYCLE"
        assert c["cycles"][-1]["library_depth"] == i
    assert c["cycles"][-1]["library_count"] == 608
    capped, status = advance(root, c, "2026-12-01T12:00Z", head)
    assert capped == c and status == "REVIEWED_LIBRARY_DEPTH_LIMIT"
    print("PASS replay, slot idempotence, tamper rejection, six layers, 608 cardinality classes")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--selftest", action="store_true")
    p.add_argument("--slot-now", action="store_true")
    p.add_argument("--state", type=Path)
    p.add_argument("--live-evolution", type=Path)
    p.add_argument("--live-semantic", type=Path)
    p.add_argument("--out", type=Path)
    p.add_argument("--slot")
    p.add_argument("--head")
    a = p.parse_args()
    if a.selftest:
        selftest()
        return
    if a.slot_now:
        print(slot_now())
        return
    require(all(x is not None for x in (a.state, a.live_evolution, a.live_semantic,
                                       a.out, a.slot, a.head)), "missing replay argument")
    require(not a.out.exists(), "output must be fresh")
    a.out.mkdir(parents=True)
    before = [p.read_bytes() for p in (a.state, a.live_evolution, a.live_semantic)]
    root, observed = actual_root(a.live_evolution, a.live_semantic, a.out / "root")
    prior = load(a.state)
    updated, status = advance(root, prior, a.slot, a.head)
    require([p.read_bytes() for p in (a.state, a.live_evolution, a.live_semantic)] == before,
            "input changed during replay")
    save(a.out / "next-state.json", updated)
    report = {"status": status, "scope": SCOPE, "observed": observed,
              "cycle_count": len(updated["cycles"]), "slot": a.slot,
              "source_sha": a.head,
              "last": updated["cycles"][-1] if updated["cycles"] else None}
    save(a.out / "report.json", report)
    print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
