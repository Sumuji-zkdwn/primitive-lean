"""Rebuild Forge's isolated growth history. Only 'fetch' needs a network."""
import argparse
import hashlib
import json
from pathlib import Path
import urllib.request

from tools.autonomy import generic_forge as gf
from tools.autonomy import forge_growth_assignment_count as assignment_count
from tools.autonomy import forge_growth_schema_count as schema_count
from tools.autonomy import forge_growth_injection_count as injection_count
from tools.autonomy import forge_growth_grouped_count as grouped_count
from tools.autonomy import forge_growth_suffix_count as suffix_count
from tools.autonomy import forge_growth as growth, forge_growth_matching as matching
from tools.autonomy import forge_growth_certified_support as certified_support
from tools.autonomy import forge_growth_edge_support as edge_support
from tools.autonomy import forge_growth_lazy_support as lazy_support
from tools.autonomy import forge_growth_shared_support as shared_support
from tools.autonomy import forge_growth_incremental_support as incremental_support
from tools.autonomy import forge_growth_matching_repair as matching_repair
from tools.autonomy import forge_growth_local_support as local_support
from tools.autonomy import forge_growth_branch_support as branch_support
from tools.autonomy import forge_growth_shift_support as shift_support
from tools.autonomy import forge_probes as probes, forge_growth_screen as screen
from tools.autonomy import forge_recombination as rc
from tools.autonomy import forge_residual as residual

FIXTURES = Path("tests/fixtures/forge_growth")
GENERATION_PROTOCOL = "forge-growth-generation-1"
REPO = "Sumuji-zkdwn/primitive-lean"
FONT = "dhepper/font8x8/8e279d2d864e79128e96188a6b9526cfa3fbfef9/"
VEGA = "vega/vega-datasets/26a83be04c055de257b9807d189a8ee409a14935/data/"
FILES = {
    "generic-forge-state.json": (f"{REPO}/{growth.GEN}/docs/autonomy/", "generic-forge-state.json", growth.STATE[0]),
    "meta-forge-state.json": (f"{REPO}/{growth.META}/docs/autonomy/", "meta-forge-state.json", growth.STATE[1]),
    "font8x8_basic.h": (FONT, "font8x8_basic.h", probes.HASHES["font8x8_basic.h"]),
    "font8x8_ext_latin.h": (FONT, "font8x8_ext_latin.h", residual.EXT_HASH),
    "seattle-weather.csv": (VEGA, "seattle-weather.csv", probes.HASHES["seattle-weather.csv"]),
}
GENOME_URL = ("https://eutils.ncbi.nlm.nih.gov/entrez/eutils/efetch.fcgi?"
              "db=nuccore&id=NC_045512.2&rettype=fasta&retmode=text")


def fetch(cache, city=False, retro=False, genome=False, digits=False, sudoku=False):
    gf.require(not cache.exists() and not cache.is_symlink(), "use a new cache directory")
    blobs = {}
    files = dict(FILES)
    if city:
        files["weather.csv"] = (VEGA, "weather.csv", screen.CITY_HASH)
    if retro:
        prefix = f"tmssngr/8x8-bitmap-font/{screen.RETRO_COMMIT}/"
        files["tmssngr-8x8.png"] = (prefix, "8x8.png", screen.RETRO_HASH)
    if genome:
        files[f"{screen.GENOME_ACCESSION}.fasta"] = (None, GENOME_URL, screen.GENOME_HASH)
    if digits:
        for name, (_, digest) in screen.DIGITS_FILES.items():
            files[name] = (None, screen.DIGITS_URL + name, digest)
    if sudoku:
        files[shared_support.FILE] = (None, shared_support.URL, shared_support.DIGEST)
    for name, (prefix, remote, expected) in files.items():
        url = remote if prefix is None else "https://raw.githubusercontent.com/" + prefix + remote
        limit = screen.DIGITS_FILES.get(name, (500000, None))[0]
        with urllib.request.urlopen(url, timeout=40) as response:
            body = response.read(limit + 1)
        gf.require(hashlib.sha256(body).hexdigest() == expected, "snapshot mismatch: " + name)
        blobs[name] = body
    cache.mkdir(parents=True)
    for name, data in blobs.items():
        with (cache / name).open("xb") as target:
            target.write(data)


def restore(cache, generation=None):
    """Re-derive the selected programs and active grammar from checked ancestry."""
    tasks = probes.tasks(cache)
    root = growth.read_state(FIXTURES / "v1/state.json")
    first, lib, original = growth.experiment(*growth.parents(cache), tasks, len(root["history"]), root)
    growth.compare(first, root)
    growth.compare(growth.report(first, lib, original, tasks),
                   growth.read_state(FIXTURES / "v1/report.json"))
    layer = residual.extend(first, lib, tasks)
    growth.compare(layer, growth.read_state(FIXTURES / "v2/operators.json"))
    residual.install(layer, lib)
    growth.compare(residual.evaluation(layer, lib, tasks, cache),
                   growth.read_state(FIXTURES / "v2/transfer.json"))
    rules = {d: {} for d in rc.WIDTH}
    for event in root["history"]:
        for row in event["rows"]:
            if "id" in row:
                rules[row["domain"]].setdefault(tuple(row["rule"]), row["id"])
    tip = gf.digest(layer)
    generations = [] if generation is None else ([generation] if isinstance(generation, Path)
                                                   else generation)
    previous = None
    for index, checkpoint in enumerate(generations):
        tip, previous = replay_generation(cache, checkpoint, lib, rules, tip, index, previous)
    return lib, rules, tip


def search_removing(d, train_dev, lib, legacy, rules, proposal):
    """Repeat selection with each participating map absent from the search pool."""
    comparisons = {}
    for parent in dict.fromkeys(proposal["parents"]):
        reduced = {name: table for name, table in lib.items() if name != parent}
        alternative = growth.grow_one(d, train_dev, reduced, legacy, rules, set())
        alternative = growth.step(d, alternative, reduced, legacy, rules.copy(), set(), 7)
        if "stop" in alternative:
            comparisons[parent] = {"stop": alternative["stop"],
                                   "evaluations": alternative["evaluations"]}
        else:
            comparisons[parent] = {
                "task": alternative["task"], "parents": alternative["parents"],
                "dev": alternative["dev"], "evaluations": alternative["evaluations"],
                "same_full_table": (alternative["verification"]["table"] ==
                                    proposal["verification"]["table"]),
            }
    return comparisons


def continuation(lib, rules, tip, tasks, ablate_all=False, remove_parents=False,
                 fixed_task_ablation=False):
    """One further round on new relations. Parent and rule vocabularies both persist."""
    decisions = []
    for d in rc.WIDTH:
        items = [t for t in tasks if t.domain == d]
        if not items:
            continue
        train_dev = {t.name: tuple(rc.Examples(d, part) for part in t.splits[:2])
                     for t in items}
        legacy, _ = rc.legacy(d)
        proposal = growth.grow_one(d, train_dev, lib[d], legacy, rules[d], set())
        record = growth.step(d, proposal, lib[d].copy(), legacy, rules[d].copy(), set(), 7)
        if "id" in record:
            t = next(t for t in items if t.name == record["task"])
            record["screen"] = screen.check(record, lib[d], *t.splits[:2], ablate_all)
            if remove_parents:
                record["search_without_parent"] = search_removing(
                    d, train_dev, lib[d], legacy, rules[d], record)
            if fixed_task_ablation:
                record["same_task_without_parent"] = search_removing(
                    d, {t.name: train_dev[t.name]}, lib[d], legacy, rules[d], record)
        decisions.append(record)
    return {"parent": tip, "screen": "support-v1", "algorithm": rc.CODE, "tasks": [t.name for t in tasks],
            "train_dev":gf.digest([t.splits[:2] for t in tasks]), "decisions":decisions}


def propose(lib, rules, tip, new, ablate_all=False, remove_parents=False,
            fixed_task_ablation=False):
    record = continuation(lib, rules, tip, new, ablate_all, remove_parents, fixed_task_ablation)
    evaluation = []
    for row in record["decisions"]:
        if "id" not in row:
            continue
        t = next(t for t in new if t.name == row["task"])
        scores = screen.scores(t.splits[0], t.splits[2], gf.DOMAIN_SIZE[t.domain])
        scores["candidate"] = residual.correct(row["verification"]["table"], t.splits[2])
        scores["parent_pool"] = residual.correct(
            rc.unpack(lib[t.domain][row["old"]], gf.DOMAIN_SIZE[t.domain]), t.splits[2])
        evaluation.append({"task":t.name, "test_sha256":gf.digest(t.splits[2]),
                           "n":len(t.splits[2]), "exact":scores})
    return {"proposal": record, "digest": gf.digest(record), "results": evaluation}


def city_report(cache, lib, rules, tip):
    streams = screen.city_splits(cache)
    result = propose(lib, rules, tip, screen.city_tasks(streams))
    result["transfer"] = screen.transfer(cache, streams, lib["signal4"])
    return result


def seal_generation(probe, source, admitted=()):
    rows = {row["id"]: row for row in probe["proposal"]["decisions"] if "id" in row}
    admitted = list(admitted)
    gf.require(len(admitted) == len(set(admitted)) and all(i in rows for i in admitted),
               "unknown admission")
    gf.require(all(rows[i]["screen"]["status"] == "review" for i in admitted),
               "held proposal cannot be admitted")
    body = {"protocol": GENERATION_PROTOCOL, "parent": probe["proposal"]["parent"],
            "source": source, "probe": probe, "admitted": admitted}
    return {**body, "digest": gf.digest(body)}


def install_generation(record, lib, rules, tip):
    gf.require(set(record) == {"protocol", "parent", "source", "probe", "admitted", "digest"},
               "generation fields")
    body = {k: record[k] for k in record if k != "digest"}
    gf.require(record["protocol"] == GENERATION_PROTOCOL and record["parent"] == tip and
               record["probe"]["proposal"]["parent"] == tip and
               record["digest"] == gf.digest(body), "generation chain")
    rows = {}
    known = {d:set(values.values()) for d, values in lib.items()}
    for row in record["probe"]["proposal"]["decisions"]:
        if "id" not in row:
            continue
        d = row["domain"]
        gf.require(d in lib and all(p in lib[d] for p in row["parents"]), "generation parent")
        packed = rc.columns(row["verification"]["table"], rc.WIDTH[d])
        checked = rc.check(d, row["rule"], lib[d][row["parents"][0]],
                           lib[d][row["parents"][1]], packed)
        gf.require(row["id"] not in rows and row["id"] not in lib[d] and
                   checked == row["verification"] and packed not in known[d],
                   "generation behaviour")
        known[d].add(packed)
        learned = {p for p in row["parents"] if p.startswith(("new/", "residual/"))}
        expected_ablation = (set(row["parents"]) if record["source"].get("ablation") == "all_parents"
                             else learned)
        gf.require(set(row["screen"]["ablation"]) == expected_ablation, "generation ablation")
        rows[row["id"]] = (row, packed)
    gf.require(len(record["admitted"]) == len(set(record["admitted"])) and
               all(i in rows for i in record["admitted"]), "generation admission")
    for identity in record["admitted"]:
        row, packed = rows[identity]
        gf.require(row["screen"]["status"] == "review", "held proposal")
        d = row["domain"]
        lib[d][identity] = packed
        rules[d].setdefault(tuple(row["rule"]), identity)
    return record["digest"]


def retro_generation(cache, lib, rules, tip):
    tasks, source = screen.retro_tasks(cache)
    return seal_generation(propose(lib, rules, tip, tasks), source)


def genome_generation(cache, lib, rules, tip):
    tasks, source = screen.genome_tasks(cache)
    source["ablation"] = "all_parents"
    source["reentry"] = {"parent": tip, "library": {d: len(v) for d, v in lib.items()},
                         "reusable_rules": {d: len(v) for d, v in rules.items()}}
    return seal_generation(propose(lib, rules, tip, tasks, ablate_all=True), source)


def eca_generation(lib, rules, tip):
    tasks, source = screen.eca_tasks()
    source["ablation"] = "all_parents"
    source["reentry"] = {"parent": tip, "library": {d: len(v) for d, v in lib.items()},
                         "reusable_rules": {d: len(v) for d, v in rules.items()}}
    return seal_generation(propose(lib, rules, tip, tasks, ablate_all=True,
                                   remove_parents=True), source)


def finite_algorithm_generation(lib, rules, tip):
    tasks, source = screen.finite_algorithm_tasks()
    source["ablation"] = "all_parents"
    source["reentry"] = {"parent": tip, "library": {d: len(v) for d, v in lib.items()},
                         "reusable_rules": {d: len(v) for d, v in rules.items()}}
    source["resource_baseline"] = {
        "training_examples": 0, "test_exact": "all", "stored_truth_table_bytes": 0,
        "method": "one direct integer formula per task"}
    probe = propose(lib, rules, tip, tasks, ablate_all=True, remove_parents=True)
    by_name = {t.name: t for t in tasks}
    for result in probe["results"]:
        result["exact"]["closed_form"] = len(by_name[result["task"]].splits[2])
        result["candidate_table_bytes_uint8"] = 256
    # The exact formula is available before the split and strictly dominates any learned table
    # that misses a row, so this generation is comparison evidence, never an admission request.
    return seal_generation(probe, source)


def digit_generation(cache, lib, rules, tip):
    tasks, source = screen.digit_tasks(cache)
    source["ablation"] = "all_parents"
    source["reentry"] = {"parent": tip, "library": {d: len(v) for d, v in lib.items()},
                         "reusable_rules": {d: len(v) for d, v in rules.items()}}
    probe = propose(lib, rules, tip, tasks, ablate_all=True, remove_parents=True,
                    fixed_task_ablation=True)
    for result in probe["results"]:
        result["candidate_table_bytes_uint16"] = 2 * gf.DOMAIN_SIZE["grid3"]
    return seal_generation(probe, source)


def matching_generation(lib, rules, tip):
    result = matching.experiment(lib, rules)
    source = result.pop("source")
    probe = {"proposal": {"parent": tip, "decisions": []}, "matching": result}
    # A classification probe does not install a binary rewrite in the operator grammar.
    return seal_generation(probe, source)


def edge_support_generation(tip, previous):
    gf.require(previous is not None and previous["digest"] == tip
               and "matching" in previous["probe"], "need the replayed matching checkpoint")
    result = edge_support.experiment(previous["probe"]["matching"]["winner"])
    source = result.pop("source")
    probe = {"proposal": {"parent": tip, "decisions": []}, "edge_support": result}
    return seal_generation(probe, source)


def certified_support_generation(lib, rules, tip, previous):
    gf.require(previous is not None and previous["digest"] == tip
               and "edge_support" in previous["probe"], "need the replayed edge support checkpoint")
    winner = matching.experiment(lib, rules)["winner"]
    gf.require(winner["table_sha256"] == previous["probe"]["edge_support"]["parent_classifier_sha256"],
               "edge support classifier does not replay")
    result = certified_support.experiment(winner)
    source = result.pop("source")
    probe = {"proposal": {"parent": tip, "decisions": []}, "certified_support": result}
    return seal_generation(probe, source)


def lazy_support_generation(lib, rules, tip, previous):
    gf.require(previous is not None and previous["digest"] == tip
               and "certified_support" in previous["probe"], "need the replayed certified support checkpoint")
    winner = matching.experiment(lib, rules)["winner"]
    result = lazy_support.experiment(winner, previous["probe"]["certified_support"])
    source = result.pop("source")
    probe = {"proposal": {"parent": tip, "decisions": []}, "lazy_support": result}
    return seal_generation(probe, source)


def shared_support_generation(cache, lib, rules, tip, previous):
    gf.require(previous is not None and previous["digest"] == tip
               and "lazy_support" in previous["probe"], "need the replayed lazy dispatch checkpoint")
    winner = matching.experiment(lib, rules)["winner"]
    result = shared_support.experiment(cache / shared_support.FILE, winner,
                                       previous["probe"]["lazy_support"])
    source = result.pop("source")
    probe = {"proposal": {"parent": tip, "decisions": []}, "shared_support": result}
    return seal_generation(probe, source)


def incremental_support_generation(lib, rules, tip, previous):
    gf.require(previous is not None and previous["digest"] == tip
               and "shared_support" in previous["probe"], "need the replayed shared support checkpoint")
    winner = matching.experiment(lib, rules)["winner"]
    result = incremental_support.experiment(winner, previous["probe"]["shared_support"])
    source = result.pop("source")
    probe = {"proposal": {"parent": tip, "decisions": []}, "incremental_support": result}
    return seal_generation(probe, source)


def matching_repair_generation(lib, rules, tip, previous):
    gf.require(previous is not None and previous["digest"] == tip
               and "incremental_support" in previous["probe"], "need the replayed incremental support checkpoint")
    winner = matching.experiment(lib, rules)["winner"]
    result = matching_repair.experiment(winner, previous["probe"]["incremental_support"])
    source = result.pop("source")
    probe = {"proposal": {"parent": tip, "decisions": []}, "matching_repair": result}
    return seal_generation(probe, source)


def local_support_generation(lib, rules, tip, previous):
    gf.require(previous is not None and previous["digest"] == tip
               and "matching_repair" in previous["probe"], "need the replayed matching repair checkpoint")
    winner = matching.experiment(lib, rules)["winner"]
    result = local_support.experiment(winner, previous["probe"]["matching_repair"])
    source = result.pop("source")
    probe = {"proposal": {"parent": tip, "decisions": []}, "local_support": result}
    return seal_generation(probe, source)


def branch_support_generation(lib, rules, tip, previous):
    gf.require(previous is not None and previous["digest"] == tip
               and "local_support" in previous["probe"], "need the replayed local support checkpoint")
    winner = matching.experiment(lib, rules)["winner"]
    result = branch_support.experiment(winner, previous["probe"]["local_support"])
    source = result.pop("source")
    probe = {"proposal": {"parent": tip, "decisions": []}, "branch_support": result}
    return seal_generation(probe, source)


def shift_support_generation(tip, previous):
    gf.require(previous is not None and previous["digest"] == tip
               and "branch_support" in previous["probe"], "need the replayed branch support checkpoint")
    result = shift_support.experiment()
    source = result.pop("source")
    probe = {"proposal": {"parent": tip, "decisions": []}, "shift_support": result}
    return seal_generation(probe, source)


def assignment_count_generation(tip, previous):
    gf.require(previous is not None and previous["digest"] == tip
               and "shift_support" in previous["probe"], "need the replayed shift support checkpoint")
    result = assignment_count.experiment()
    source = result.pop("source")
    probe = {"proposal": {"parent": tip, "decisions": []}, "assignment_count": result}
    return seal_generation(probe, source)


def schema_count_generation(tip, previous):
    gf.require(previous is not None and previous["digest"] == tip
               and "assignment_count" in previous["probe"], "need the replayed assignment count checkpoint")
    result = schema_count.experiment()
    source = result.pop("source")
    probe = {"proposal": {"parent": tip, "decisions": []}, "schema_count": result}
    return seal_generation(probe, source)


def injection_count_generation(tip, previous):
    gf.require(previous is not None and previous["digest"] == tip
               and "schema_count" in previous["probe"], "need the replayed schema factors")
    result = injection_count.experiment()
    source = result.pop("source")
    probe = {"proposal": {"parent": tip, "decisions": []}, "injection_count": result}
    return seal_generation(probe, source)


def grouped_count_generation(tip, previous):
    gf.require(previous is not None and previous["digest"] == tip
               and "injection_count" in previous["probe"], "need the replayed rectangular counts")
    result = grouped_count.experiment()
    source = result.pop("source")
    probe = {"proposal": {"parent": tip, "decisions": []}, "grouped_count": result}
    return seal_generation(probe, source)


def suffix_count_generation(tip, previous):
    gf.require(previous is not None and previous["digest"] == tip
               and "grouped_count" in previous["probe"], "need the replayed grouped counts")
    result = suffix_count.experiment()
    source = result.pop("source")
    probe = {"proposal": {"parent": tip, "decisions": []}, "suffix_count": result}
    return seal_generation(probe, source)


GENERATION_RECIPES = (
    lambda cache, lib, rules, tip, previous: retro_generation(cache, lib, rules, tip),
    lambda cache, lib, rules, tip, previous: genome_generation(cache, lib, rules, tip),
    lambda cache, lib, rules, tip, previous: eca_generation(lib, rules, tip),
    lambda cache, lib, rules, tip, previous: finite_algorithm_generation(lib, rules, tip),
    lambda cache, lib, rules, tip, previous: digit_generation(cache, lib, rules, tip),
    lambda cache, lib, rules, tip, previous: matching_generation(lib, rules, tip),
    lambda cache, lib, rules, tip, previous: edge_support_generation(tip, previous),
    lambda cache, lib, rules, tip, previous: certified_support_generation(lib, rules, tip, previous),
    lambda cache, lib, rules, tip, previous: lazy_support_generation(lib, rules, tip, previous),
    shared_support_generation,
    lambda cache, lib, rules, tip, previous: incremental_support_generation(lib, rules, tip, previous),
    lambda cache, lib, rules, tip, previous: matching_repair_generation(lib, rules, tip, previous),
    lambda cache, lib, rules, tip, previous: local_support_generation(lib, rules, tip, previous),
    lambda cache, lib, rules, tip, previous: branch_support_generation(lib, rules, tip, previous),
    lambda cache, lib, rules, tip, previous: shift_support_generation(tip, previous),
    lambda cache, lib, rules, tip, previous: assignment_count_generation(tip, previous),
    lambda cache, lib, rules, tip, previous: schema_count_generation(tip, previous),
    lambda cache, lib, rules, tip, previous: injection_count_generation(tip, previous),
    lambda cache, lib, rules, tip, previous: grouped_count_generation(tip, previous),
    lambda cache, lib, rules, tip, previous: suffix_count_generation(tip, previous),
)


def replay_generation(cache, checkpoint, lib, rules, tip, index, previous=None):
    """Recompute evidence with the reviewed recipe for this position in the chain."""
    gf.require(0 <= index < len(GENERATION_RECIPES), "no reviewed generation recipe")
    recorded = growth.read_state(checkpoint)
    expected = GENERATION_RECIPES[index](cache, lib, rules, tip, previous)
    growth.compare(expected, recorded)
    return install_generation(expected, lib, rules, tip), expected


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("action", choices=["fetch", "verify", "apply", "probe"])
    p.add_argument("--cache", type=Path, required=True)
    p.add_argument("--operator")
    p.add_argument("--value", type=int)
    p.add_argument("--extra", type=Path)
    p.add_argument("--out", type=Path)
    p.add_argument("--with-city", action="store_true", help="include New York replication")
    p.add_argument("--with-retro", action="store_true", help="include the independent retro font")
    p.add_argument("--with-genome", action="store_true", help="include the pinned NCBI sequence")
    p.add_argument("--with-eca", action="store_true", help="include generated Rule 30/110 probes")
    p.add_argument("--with-algorithms", action="store_true",
                   help="include disjoint public finite-algorithm probes")
    p.add_argument("--with-digits", action="store_true", help="include UCI handwritten digits")
    p.add_argument("--with-matching", action="store_true", help="include graph matching classes")
    p.add_argument("--with-edge-support", action="store_true", help="include assignment edge filtering")
    p.add_argument("--with-certified-support", action="store_true", help="include certified assignment filtering")
    p.add_argument("--with-lazy-support", action="store_true", help="include lazy dispatch on Sudoku units")
    p.add_argument("--with-shared-support", action="store_true", help="include shared cofactor states on public Sudoku")
    p.add_argument("--with-incremental-support", action="store_true",
                   help="include deletion-only support transfer on N-queens")
    p.add_argument("--with-matching-repair", action="store_true",
                   help="include assignment witness repair on Latin-square paths")
    p.add_argument("--with-local-support", action="store_true",
                   help="include local cycle filtering on tournament slot assignments")
    p.add_argument("--with-branch-support", action="store_true",
                   help="include branch restoration on all-interval difference assignments")
    p.add_argument("--with-shift-support", action="store_true",
                   help="include assignment support with spare workers")
    p.add_argument("--with-assignment-count", action="store_true",
                   help="include exact perfect-assignment counts after edge deletions")
    p.add_argument("--with-schema-count", action="store_true",
                   help="include retained counts of unchanged schema components")
    p.add_argument("--with-injection-count", action="store_true",
                   help="include retained exact counts with spare candidates")
    p.add_argument("--with-grouped-count", action="store_true",
                   help="include exact counts over interchangeable candidates")
    p.add_argument("--with-suffix-count", action="store_true",
                   help="include exact counts over classes of remaining candidates")
    p.add_argument("--generation", type=Path, action="append", default=[],
                   help="verified prior generation to re-enter; repeat in chain order")
    args = p.parse_args()
    gf.require(not (args.with_city or args.with_retro or args.with_genome or args.with_eca
                    or args.with_algorithms or args.with_digits or args.with_matching or args.with_edge_support
                    or args.with_certified_support or args.with_lazy_support or args.with_shared_support
                    or args.with_incremental_support or args.with_matching_repair or args.with_local_support
                    or args.with_branch_support or args.with_shift_support or args.with_assignment_count
                    or args.with_schema_count or args.with_injection_count or args.with_grouped_count
                    or args.with_suffix_count)
               or args.action in ("fetch", "verify"),
               "invalid external action")
    gf.require(not args.with_eca or (args.action == "verify" and args.with_retro and args.with_genome),
               "ECA replay requires the two preceding generations")
    gf.require(not args.with_algorithms or (args.action == "verify" and args.with_eca),
               "finite-algorithm replay requires the preceding generations")
    gf.require(not args.with_digits or args.action == "fetch" or args.with_algorithms,
               "digit replay requires the preceding generations")
    gf.require(not args.with_matching or (args.action == "verify" and args.with_digits),
               "matching replay requires the preceding generations")
    gf.require(not args.with_edge_support or (args.action == "verify" and args.with_matching),
               "edge-support replay requires the matching generation")
    gf.require(not args.with_certified_support or (args.action == "verify" and args.with_edge_support),
               "certified support replay requires the edge-support generation")
    gf.require(not args.with_lazy_support or (args.action == "verify" and args.with_certified_support),
               "lazy dispatch replay requires the certified support generation")
    gf.require(not args.with_shared_support or args.action == "fetch" or args.with_lazy_support,
               "shared cofactor replay requires the lazy dispatch generation")
    gf.require(not args.with_incremental_support or (args.action == "verify" and args.with_shared_support),
               "incremental support replay requires the shared cofactor generation")
    gf.require(not args.with_matching_repair or (args.action == "verify" and args.with_incremental_support),
               "matching repair replay requires the incremental support generation")
    gf.require(not args.with_local_support or (args.action == "verify" and args.with_matching_repair),
               "local support replay requires the matching repair generation")
    gf.require(not args.with_branch_support or (args.action == "verify" and args.with_local_support),
               "branch support replay requires the local support generation")
    gf.require(not args.with_shift_support or (args.action == "verify" and args.with_branch_support),
               "shift support replay requires the branch support generation")
    gf.require(not args.with_assignment_count or (args.action == "verify" and args.with_shift_support),
               "assignment count replay requires the shift support generation")
    gf.require(not args.with_schema_count or (args.action == "verify" and args.with_assignment_count),
               "schema count replay requires the assignment count generation")
    gf.require(not args.with_injection_count or (args.action == "verify" and args.with_schema_count),
               "injection count replay requires the schema count generation")
    gf.require(not args.with_grouped_count or (args.action == "verify" and args.with_injection_count),
               "grouped count replay requires the injection count generation")
    gf.require(not args.with_suffix_count or (args.action == "verify" and args.with_grouped_count),
               "suffix count replay requires the grouped count generation")
    gf.require(not args.generation or not (args.with_city or args.with_retro),
               "external replay starts from the base generation")
    if args.action == "fetch":
        gf.require(not args.generation, "fetch has no generation")
        fetch(args.cache, args.with_city, args.with_retro, args.with_genome, args.with_digits, args.with_shared_support)
        return
    if args.action == "probe":
        gf.require(args.extra and args.out and not args.out.exists() and not args.out.is_symlink(),
                   "supply --extra and a fresh --out")
    lib, rules, tip = restore(args.cache, args.generation)
    if args.action == "apply":
        domains = [d for d in lib if args.operator in lib[d]]
        gf.require(len(domains) == 1 and args.value is not None and
                   0 <= args.value < gf.DOMAIN_SIZE[domains[0]], "operator or input")
        d = domains[0]
        value = rc.unpack(lib[d][args.operator], gf.DOMAIN_SIZE[d])[args.value]
        print(json.dumps({"id":args.operator, "x":args.value, "y":value}))
    elif args.action == "probe":
        original = probes.tasks(args.cache)
        new = probes.tasks(args.cache, args.extra)[len(original):]
        result = propose(lib, rules, tip, new)
        with args.out.open("x") as f:
            json.dump(result, f, sort_keys=True, indent=2)
    else:
        if args.with_city:
            growth.compare(city_report(args.cache, lib, rules, tip),
                           growth.read_state(FIXTURES / "v3/transfer.json"))
        generations = []
        previous = None
        selected = (args.with_retro, args.with_genome, args.with_eca, args.with_algorithms,
                    args.with_digits, args.with_matching, args.with_edge_support, args.with_certified_support,
                    args.with_lazy_support, args.with_shared_support, args.with_incremental_support,
                    args.with_matching_repair, args.with_local_support, args.with_branch_support,
                    args.with_shift_support, args.with_assignment_count, args.with_schema_count,
                    args.with_injection_count, args.with_grouped_count, args.with_suffix_count)
        for index, include in enumerate(selected):
            if not include:
                continue
            path = FIXTURES / f"v{index + 4}/generation.json"
            tip, previous = replay_generation(args.cache, path, lib, rules, tip, index, previous)
            generations.append(previous)
        print(json.dumps({"verified":tip, "library":{d:len(v) for d, v in lib.items()},
                          "reusable_rules":{d:len(v) for d, v in rules.items()},
                          "generation_admitted": [g["admitted"] for g in generations]}))


if __name__ == "__main__":
    main()
