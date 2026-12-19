"""PR regression using the two data-only inputs of Evolution run 48478501670.

Artifact 16369670688 contains state.json (branch commit 14191c38f370418bcf4b58d07f696e959ef8f69e)
and semantic.json (10ba62b26f7ff1c3efe4f28fdf70ef2955862d77). Their raw SHA-256
digests are checked below. Output is confined to the supplied directory.
"""
import argparse
from pathlib import Path
from unittest import TestCase
from unittest.mock import patch

from tools.autonomy import forge_lean_certificate as cert
from tools.autonomy import forge_lean_evolution as evo
from tools.autonomy import forge_lean_feedback as fb
from tools.autonomy import forge_lean_saturation as saturation
from tools.autonomy import semantic_forge as sf


FIXTURE = evo.ROOT / "tests/fixtures/forge_lean_rank_48478501670"
STATE_SHA = "3ecf1275d171b2af649262e4a162d4abcb26047e70d0ffbdeffa03846f7d4370"
SEMANTIC_SHA = "ece95558a5af6d2a2124de89e08f1f71920bee9858ba3a4e94ff2b32f65dfcb2"
RECIPE = ["orient_seed_even", "seed:reversible"]


def audited_replay(checked_seeds):
    """Kernel-check each distinct source once; re-audit the log on identical test replays."""
    kernel = evo.check_lean
    logs = {}
    if checked_seeds is not None:
        for name in ("base", "rank", "promoted", "reversible"):
            stage = checked_seeds / name
            source = stage / "Certificate.lean"
            mapping = fb.read(stage / "mapping.json")
            assert mapping["status"] == "KERNEL_AND_AXIOM_AUDIT_PASSED"
            assert mapping["certificate_sha256"] == fb.sha(source)
            logs[source.read_bytes()] = (stage / "lean.log").read_bytes()

    def check(stage):
        source = (stage / "Certificate.lean").read_bytes()
        log = stage / "lean.log"
        if source in logs:
            log.write_bytes(logs[source])
            cert.audit(stage)
        else:
            kernel(stage)
            logs[source] = log.read_bytes()

    return patch.object(evo, "check_lean", check)


def preview_regression(out, head):
    """Regenerate the two December snapshots locally, without fetching either ledger."""
    dec10 = "b8867a18d74e51f750e80e3dbf21f619cb14b9e9"
    dec13 = "0fa6917fec5a6821d37263d41175fd4e262cb708"
    semantic = FIXTURE / "semantic.json"
    evo.cycle(FIXTURE / "state.json", semantic, "2026-12-10", dec10, out / "seventh")
    for day in range(11, 19):
        folder = out / f"semantic-{day}"
        source = dec10 if day <= 13 else dec13
        sf.prepare(semantic, f"2026-12-{day}", source, folder)
        sf.receipt(semantic, source, folder, folder / "semantic.json")
        semantic = folder / "semantic.json"
        if day == 13:
            evo.cycle(out / "seventh/next-state.json", semantic, "2026-12-13", dec13, out / "eighth")
    state = out / "eighth/next-state.json"
    hashes = fb.sha(state), fb.sha(semantic)
    assert hashes == ("45dad992a265e70e98522d4165be505bdb0b0affd460e6fac56429374d5ac64c",
                      "d0452e015da00f396756bf53bb640a5a15eb34f9e1f4fe4f37ab9eb17171a758")
    day = "2026-12-19"
    preview = out / "preview"
    evo.preview_rank255(state, semantic, day, head, preview)
    report = fb.read(preview / "report.json")
    assert report["status"] == "RANK255_PREVIEW" and report["generation_limit"] == 8
    assert "receipt" not in report and not (preview / "next-state.json").exists()
    assert report["recipe"] == ["restrict_upper_three_zero", "e:52e30d367ff9a3755c40b3c1"]
    assert [r["rank"] for r in report["rank_family"]] == [229, 247, 253, 255]
    assert report["invariant"] == {"kind": "rank_gap", "members": [229]}
    assert report["witness"] == [2, 3] and report["alphabet_size"] == 39
    stage = preview / "candidate-9"
    mapping = fb.read(stage / "mapping.json")
    assert mapping["status"] == "KERNEL_AND_AXIOM_AUDIT_PASSED"
    assert mapping["theorem_count"] == 48 and len(mapping["alphabet"]) == 39
    assert {"candidate_not_word", "candidate_not_macros"} <= set(mapping["theorems"])
    expected = bytes(3 if x == 2 else x for x in range(256))
    assert (stage / "candidate.bin").read_bytes() == expected
    assert len(set(mapping["probe_outputs"])) == 230
    assert [expected[i] for i in mapping["probe_inputs"]] == mapping["probe_outputs"]
    assert fb.sha(stage / "Certificate.lean") == "c17f243e61ad2e17fde4fca2d1bf4257dfe7448e5fb03f66a6101b9d2997b0f3"

    finite = report["hypothetical_saturation_finite_checks"]
    assert finite["pre_admission_kernel_profiles"]["alternative_excluded"]
    assert finite["post_admission_singular_cap"] == 255
    assert finite["group"]["pair_orbit"] == 65280
    assert finite["group"]["transposition"] == [119, 221]
    assert finite["elementary_collapses_reached_le_5"] == 22
    assert finite["example"]["exact_minimum_length"] == 7
    assert finite["example"]["word"] == ["p:add_one"] * 3 + [
        "seed:reversible", saturation.CANDIDATE, "seed:reversible", "p:add_one"]

    # Replay the inputs with the same audited sources. Reject a substituted
    # parent, a false collision, and re-admission against the extended alphabet.
    _, _, tables, _ = evo.prepare_cycle(state, semantic, day, head, out / "recheck")
    check = TestCase()
    parent = report["recipe"][1]
    with check.assertRaisesRegex(ValueError, "generation-eight table drift"):
        evo.evaluate(report["recipe"], {**tables, parent: tables["seed:rank"]})
    with check.assertRaisesRegex(ValueError, "collision"):
        evo.certificate(tables, expected, report["invariant"], [0, 1], out / "bad-pair")
    extended = {**tables, saturation.CANDIDATE: expected}
    assert evo.search(extended)[0] is None
    with check.assertRaisesRegex(ValueError, "does not separate"):
        evo.certificate(extended, expected, {"kind": "rank_gap", "members": [255]},
                        [2, 3], out / "duplicate")
    with check.assertRaisesRegex(ValueError, "missing saturation witness"):
        saturation.analyze({k: v for k, v in tables.items() if k != "p:rotate_left"}, expected)
    with check.assertRaises(FileExistsError):
        evo.preview_rank255(state, semantic, day, head, preview)

    # Same history, same day, both production entry points still stop at eight.
    evo.cycle(state, semantic, day, head, out / "auto")
    evo.manual_batch(state, semantic, day, head, out / "manual", "12345", 5)
    for mode in ("auto", "manual"):
        assert fb.read(out / mode / "report.json")["status"] == "MAINTENANCE_LIMIT"
        assert fb.sha(out / mode / "next-state.json") == hashes[0]
    assert (fb.sha(state), fb.sha(semantic)) == hashes
    print("PASS rank-255 preview, 39-letter kernel certificate, finite saturation, length 7 and both limits")


def regression(out, head, checked_seeds):
    state, semantic = FIXTURE / "state.json", FIXTURE / "semantic.json"
    assert fb.sha(state) == STATE_SHA and fb.sha(semantic) == SEMANTIC_SHA
    first, restart = out / "first", out / "restart"
    # Independent closed-form reference: the seed toggles bit 0 exactly
    # when the other three base-four samples have even sum.
    candidate = [
        x + 1 if x % 2 == 0 and sum(x // 4**i % 4 for i in (1, 2, 3)) % 2 == 0 else x
        for x in range(256)
    ]
    assert len(set(candidate)) == 192 and candidate[0] == candidate[1] == 1
    assert evo.fingerprint(candidate) == "dbaf7099be0f6f6f9e8b251208f50016d8cf10caba56f22c5f949693b4662e1e"
    with audited_replay(checked_seeds):
        evo.cycle(state, semantic, "2026-12-10", head, first)
        report = fb.read(first / "report.json")
        assert report["status"] == "NEW_KERNEL_VERIFIED_RECEIPT" and report["previous_generations"] == 6
        assert report["semantic_count"] == 15 and len(report["production_symbols"]) == 29
        search = report["search"]
        assert (search["generated"], search["distinct"], search["separating"]) == (4096, 872, 0)
        assert not search["group_extension"]["available_invariants"]
        rank_stats = search["rank_extension"]
        assert (rank_stats["rank_cap"], rank_stats["candidate_rank"], rank_stats["separating"]) == (175, 192, 1)
        original, saved = fb.read(state)["receipts"], fb.read(first / "next-state.json")["receipts"]
        assert len(saved) == 7 and saved[:6] == original
        for old in original:
            source = first / f"history-{old['generation']}" / "Certificate.lean"
            assert fb.sha(source) == old["certificate_sha256"]
        row = saved[-1]
        assert row == report["receipt"] and row["generation"] == 7 and row["recipe"] == RECIPE
        assert row["witness"] == [0, 1] and row["behavior_sha256"] == evo.fingerprint(candidate)
        assert row["previous_sha256"] == original[-1]["chain_sha256"]
        assert row["invariant"] == {"kind": "rank_gap", "members": [175]}
        assert fb.sha(first / "new/Certificate.lean") == row["certificate_sha256"]
        mapping = fb.read(first / "new/mapping.json")
        assert mapping["status"] == "KERNEL_AND_AXIOM_AUDIT_PASSED"
        assert {"candidate_not_word", "candidate_not_macros"} <= set(mapping["theorems"])
        source = " ".join((first / "new/Certificate.lean").read_text(encoding="utf-8").split())
        assert ("theorem candidate_not_macros {κ : Type*} (code : κ → List (Fin 29)) "
                "(word : List κ) : candidate ≠ run (generated alphabet code) word") in source

        evo.cycle(first / "next-state.json", semantic, "2026-12-11", head, restart)
        resumed = fb.read(restart / "report.json")
        assert resumed["status"] == "NEW_KERNEL_VERIFIED_RECEIPT"
        assert resumed["previous_generations"] == 7
        assert resumed["production_symbols"][-1] == report["new_production_symbol"]
        extended = fb.read(restart / "next-state.json")["receipts"]
        assert len(extended) == 8 and extended[:7] == saved
        eighth = extended[-1]
        assert eighth == resumed["receipt"] and eighth["generation"] == 8
        assert eighth["recipe"] == ["orient_parent_even", "e:8518173012edf0e77b393ecd"]
        # Independent reference for the oriented generation-six table.
        oriented = [
            x + 1 if x % 4 == 2 and all(x // 4**i % 4 < 3 for i in (1, 2, 3)) else x
            for x in range(256)
        ]
        assert len(set(oriented)) == 229 and oriented[2] == oriented[3] == 3
        assert all(oriented[y] == y for y in oriented)
        assert eighth["behavior_sha256"] == evo.fingerprint(oriented)
        assert eighth["witness"] == [2, 3] and eighth["invariant"] == {"kind": "rank_gap", "members": [192]}
        assert eighth["previous_sha256"] == row["chain_sha256"]
        assert fb.sha(restart / "new/Certificate.lean") == eighth["certificate_sha256"]
        mapping = fb.read(restart / "new/mapping.json")
        assert mapping["status"] == "KERNEL_AND_AXIOM_AUDIT_PASSED"
        assert {"candidate_not_word", "candidate_not_macros"} <= set(mapping["theorems"])
        assert (restart / "history-7/Certificate.lean").read_bytes() == (first / "new/Certificate.lean").read_bytes()
        rank_stats = resumed["search"]["rank_extension"]
        assert (rank_stats["rank_cap"], rank_stats["candidate_rank"], rank_stats["separating"]) == (192, 229, 1)

        limited = out / "limited"
        evo.cycle(restart / "next-state.json", semantic, "2026-12-12", head, limited)
        assert fb.read(limited / "report.json")["status"] == "MAINTENANCE_LIMIT"
        assert fb.read(limited / "next-state.json")["receipts"] == extended
        assert (limited / "history-8/Certificate.lean").read_bytes() == (restart / "new/Certificate.lean").read_bytes()

        # Recomputing the chain hash forces replay to examine the false
        # collision itself, rather than rejecting a broken checksum early.
        tampered = fb.read(first / "next-state.json")
        bad = tampered["receipts"][-1]
        bad["witness"] = [0, 2]
        bad["chain_sha256"] = evo.digest({k: v for k, v in bad.items() if k != "chain_sha256"})
        bad_path = out / "false-collision.json"
        fb.write(bad_path, tampered)
        try:
            evo.cycle(bad_path, semantic, "2026-12-11", head, out / "rejected")
        except ValueError as exc:
            assert "collision" in str(exc), str(exc)
        else:
            raise AssertionError("accepted false collision in a rehashed receipt")

        tampered = fb.read(restart / "next-state.json")
        bad = tampered["receipts"][-1]
        bad["recipe"][1] = "e:" + saved[4]["chain_sha256"][:24]
        bad["chain_sha256"] = evo.digest({k: v for k, v in bad.items() if k != "chain_sha256"})
        bad_path = out / "wrong-parent.json"
        fb.write(bad_path, tampered)
        try:
            evo.cycle(bad_path, semantic, "2026-12-12", head, out / "rejected-parent")
        except ValueError as exc:
            assert "unreviewed historical rank recipe" in str(exc), str(exc)
        else:
            raise AssertionError("accepted a substituted parent in a rehashed receipt")
        preview_regression(out / "december", head)
    print("PASS six source hashes, rank-192 and rank-229 certificates, replay at generation limit and tamper rejection")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--checked-seeds", type=Path)
    parser.add_argument("--head", required=True)
    args = parser.parse_args()
    regression(args.output, args.head, args.checked_seeds)
