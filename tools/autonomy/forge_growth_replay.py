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
REPO = "Sumuji-zkdwn/primitive-lean"
FONT = "dhepper/font8x8/8e279d2d864e79128e96188a6b9526cfa3fbfef9/"
VEGA = "vega/vega-datasets/26a83be04c055de257b9807d189a8ee409a14935/data/"
FILES = {
    "generic-forge-state.json": (f"{REPO}/{growth.GEN}/docs/autonomy/", growth.STATE[0]),
    "meta-forge-state.json": (f"{REPO}/{growth.META}/docs/autonomy/", growth.STATE[1]),
    "font8x8_basic.h": (FONT, probes.HASHES["font8x8_basic.h"]),
    "font8x8_ext_latin.h": (FONT, residual.EXT_HASH),
    "seattle-weather.csv": (VEGA, probes.HASHES["seattle-weather.csv"]),
}


def fetch(cache, city=False):
    gf.require(not cache.exists() and not cache.is_symlink(), "use a new cache directory")
    blobs = {}
    files = dict(FILES)
    if city:
        files["weather.csv"] = (VEGA, screen.CITY_HASH)
    for name, (prefix, expected) in files.items():
        url = "https://raw.githubusercontent.com/" + prefix + name
        with urllib.request.urlopen(url, timeout=40) as response:
            body = response.read(500001)
        gf.require(hashlib.sha256(body).hexdigest() == expected, "snapshot mismatch: " + name)
        blobs[name] = body
    cache.mkdir(parents=True)
    for name, data in blobs.items():
        with (cache / name).open("xb") as target:
            target.write(data)


def restore(cache):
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
    return lib, rules, gf.digest(layer)


def continuation(lib, rules, tip, tasks):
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
            record["screen"] = screen.check(record, lib[d], *t.splits[:2])
        decisions.append(record)
    return {"parent": tip, "screen": "support-v1", "algorithm": rc.CODE, "tasks": [t.name for t in tasks],
            "train_dev":gf.digest([t.splits[:2] for t in tasks]), "decisions":decisions}


def propose(lib, rules, tip, new):
    record = continuation(lib, rules, tip, new)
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


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("action", choices=["fetch", "verify", "apply", "probe"])
    p.add_argument("--cache", type=Path, required=True)
    p.add_argument("--operator")
    p.add_argument("--value", type=int)
    p.add_argument("--extra", type=Path)
    p.add_argument("--out", type=Path)
    p.add_argument("--with-city", action="store_true", help="include New York replication")
    args = p.parse_args()
    gf.require(not args.with_city or args.action in ("fetch", "verify"), "invalid city action")
    if args.action == "fetch":
        fetch(args.cache, args.with_city)
        return
    if args.action == "probe":
        gf.require(args.extra and args.out and not args.out.exists() and not args.out.is_symlink(),
                   "supply --extra and a fresh --out")
    lib, rules, tip = restore(args.cache)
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
        print(json.dumps({"verified":tip, "library":{d:len(v) for d, v in lib.items()},
                          "reusable_rules":{d:len(v) for d, v in rules.items()}}))


if __name__ == "__main__":
    main()
