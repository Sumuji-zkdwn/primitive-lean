"""Rebuild Forge's isolated growth history. Only 'fetch' needs a network."""
import argparse
import hashlib
import json
from pathlib import Path
import urllib.request

from tools.autonomy import generic_forge as gf
from tools.autonomy import forge_growth as growth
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


def fetch(cache, city=False, retro=False, genome=False):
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
    for name, (prefix, remote, expected) in files.items():
        url = remote if prefix is None else "https://raw.githubusercontent.com/" + prefix + remote
        with urllib.request.urlopen(url, timeout=40) as response:
            body = response.read(500001)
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
    for checkpoint in generations:
        tip = install_generation(growth.read_state(checkpoint), lib, rules, tip)
    return lib, rules, tip


def continuation(lib, rules, tip, tasks, ablate_all=False, remove_parents=False):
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
                comparisons = {}
                for parent in dict.fromkeys(record["parents"]):
                    reduced = {name: table for name, table in lib[d].items() if name != parent}
                    alternative = growth.grow_one(d, train_dev, reduced, legacy, rules[d], set())
                    alternative = growth.step(d, alternative, reduced.copy(), legacy,
                                              rules[d].copy(), set(), 7)
                    if "id" not in alternative:
                        comparisons[parent] = {"stop": alternative["stop"],
                                               "evaluations": alternative["evaluations"]}
                    else:
                        comparisons[parent] = {
                            "task": alternative["task"], "parents": alternative["parents"],
                            "dev": alternative["dev"], "evaluations": alternative["evaluations"],
                            "same_full_table": (alternative["verification"]["table"] ==
                                                record["verification"]["table"])}
                record["search_without_parent"] = comparisons
        decisions.append(record)
    return {"parent": tip, "screen": "support-v1", "algorithm": rc.CODE, "tasks": [t.name for t in tasks],
            "train_dev":gf.digest([t.splits[:2] for t in tasks]), "decisions":decisions}


def propose(lib, rules, tip, new, ablate_all=False, remove_parents=False):
    record = continuation(lib, rules, tip, new, ablate_all, remove_parents)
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
    p.add_argument("--generation", type=Path, action="append", default=[],
                   help="verified prior generation to re-enter; repeat in chain order")
    args = p.parse_args()
    gf.require(not (args.with_city or args.with_retro or args.with_genome or args.with_eca
                    or args.with_algorithms)
               or args.action in ("fetch", "verify"),
               "invalid external action")
    gf.require(not args.with_eca or (args.action == "verify" and args.with_retro and args.with_genome),
               "ECA replay requires the two preceding generations")
    gf.require(not args.with_algorithms or (args.action == "verify" and args.with_eca),
               "finite-algorithm replay requires the preceding generations")
    gf.require(not args.generation or not (args.with_city or args.with_retro),
               "external replay starts from the base generation")
    if args.action == "fetch":
        gf.require(not args.generation, "fetch has no generation")
        fetch(args.cache, args.with_city, args.with_retro, args.with_genome)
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
        if args.with_retro:
            generation = retro_generation(args.cache, lib, rules, tip)
            growth.compare(generation, growth.read_state(FIXTURES / "v4/generation.json"))
            tip = install_generation(generation, lib, rules, tip)
            generations.append(generation)
        if args.with_genome:
            generation = genome_generation(args.cache, lib, rules, tip)
            growth.compare(generation, growth.read_state(FIXTURES / "v5/generation.json"))
            tip = install_generation(generation, lib, rules, tip)
            generations.append(generation)
        if args.with_eca:
            generation = eca_generation(lib, rules, tip)
            growth.compare(generation, growth.read_state(FIXTURES / "v6/generation.json"))
            tip = install_generation(generation, lib, rules, tip)
            generations.append(generation)
        if args.with_algorithms:
            generation = finite_algorithm_generation(lib, rules, tip)
            growth.compare(generation, growth.read_state(FIXTURES / "v7/generation.json"))
            tip = install_generation(generation, lib, rules, tip)
            generations.append(generation)
        print(json.dumps({"verified":tip, "library":{d:len(v) for d, v in lib.items()},
                          "reusable_rules":{d:len(v) for d, v in rules.items()},
                          "generation_admitted": [g["admitted"] for g in generations]}))


if __name__ == "__main__":
    main()
