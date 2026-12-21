"""Check how a newly constructed map behaves on its task's actual input support."""
from collections import Counter
import csv
from decimal import Decimal
from functools import reduce
import hashlib
from itertools import combinations
from operator import or_

from tools.autonomy import generic_forge as gf
from tools.autonomy import forge_probes as probes, forge_recombination as rc, forge_residual as residual


CITY_HASH = "27219f1ca8dbd94c9b6f4b9f4f52ab2f1eb33dfdcf719cd9fc6481ed50b74549"


def fixed_fill(train, n):
    """Preserve unchanged positions and predict a single joint mode for all other bits."""
    mask = reduce(or_, (x ^ y for x, y in train))
    counts = Counter(y & mask for _, y in train)
    v = min(counts, key=lambda y: (-counts[y], y))
    return mask, v, [(x & ~mask) | v for x in range(n)]


def scores(train, data, n):
    refs = probes.baselines(train, data)
    refs["fixed_fill"] = residual.correct(fixed_fill(train, n)[2], data)
    return refs


def check(row, lib, train, dev):
    """Hold weak proposals before opening the test labels. Do not update either vocabulary."""
    n = gf.DOMAIN_SIZE[row["domain"]]
    support = {x for split in (train, dev) for x, _ in split}
    table = row["verification"]["table"]
    mask, value, fixed = fixed_fill(train, n)
    baseline = scores(train, dev, n)
    baseline["parent_pool"] = residual.correct(rc.unpack(lib[row["old"]], n), dev)
    correct = residual.correct(table, dev)
    changes = {}
    a, b = row["parents"]
    for name in (a, b):
        if not name.startswith(("new/", "residual/")):
            continue
        alt = rc.apply(row["rule"], lib["identity" if a == name else a],
                       lib["identity" if b == name else b], (1 << n) - 1)
        vals = rc.unpack(alt, n)
        changes[name] = {"all": sum(u != v for u, v in zip(vals, table)),
                         "support": sum(vals[x] != table[x] for x in support),
                         "dev_exact": residual.correct(vals, dev)}
    reasons = []
    if all(table[x] == fixed[x] for x in support):
        reasons.append("FIXED_FILL_ON_SUPPORT")
    if changes and not any(c["support"] for c in changes.values()):
        reasons.append("NO_LEARNED_PARENT_EFFECT_ON_SUPPORT")
    if correct - max(baseline.values()) < max(2, (len(dev)+99)//100):
        reasons.append("NO_DEV_MARGIN")
    return {"status": "hold" if reasons else "review", "reasons": reasons,
            "inputs": len(support), "mask": mask, "fill": value,
            "ablation": changes, "dev_exact": correct, "references": baseline}


def city_splits(cache):
    """Keep the Seattle thresholds and year boundaries fixed on New York."""
    source = cache / "weather.csv"
    gf.require(not source.is_symlink() and source.stat().st_size < 500000
               and hashlib.sha256(source.read_bytes()).hexdigest() == CITY_HASH, "city data drift")
    with source.open() as fh:
        rows = list(csv.DictReader(fh))
    locations = {k: [r for r in rows if r["location"] == k] for k in ("Seattle", "New York")}
    with (cache / "seattle-weather.csv").open() as fh:
        original = list(csv.DictReader(fh))
    gf.require([(r["date"], r["wind"]) for r in original] ==
               [(r["date"], r["wind"]) for r in locations["Seattle"]], "Seattle mismatch")
    gf.require([r["date"] for r in original] ==
               [r["date"] for r in locations["New York"]], "date mismatch")
    train = sorted(Decimal(r["wind"]) for r in original if r["date"] < "2014")
    cut = [train[len(train)*i//4] for i in (1, 2, 3)]
    series = [sum(Decimal(r["wind"]) > c for c in cut) for r in locations["New York"]]
    periods = (series[:731], series[731:1096], series[1096:])
    return [[sum(v << (2*j) for j, v in enumerate(seq[i:i+4]))
             for i in range(len(seq)-3)] for seq in periods]


def city_tasks(streams):
    tasks = []
    for i, j in combinations(range(4), 2):
        mask = (3 << (2*i)) | (3 << (2*j))
        splits = tuple([(y & ~mask, y) for y in seq] for seq in streams)
        tasks.append(probes.validate(probes.Task(f"newyork/wind-gap-{i}-{j}", "signal4", splits)))
    return tasks


def transfer(cache, streams, library):
    """Evaluate a frozen table, including both source and local training modes."""
    source = next(t for t in probes.tasks(cache) if t.name == "wind/recover-1")
    models = residual.simple_models(source)
    key = "residual/signal4/01"
    models[key] = rc.unpack(library[key], 256)
    local = [[(y & ~12, y) for y in seq] for seq in streams]
    models["seattle_fill"] = fixed_fill(source.splits[0], 256)[2]
    models["ny_fill"] = fixed_fill(local[0], 256)[2]
    models["adjacent_max"] = [x | (max(x & 3, (x >> 4) & 3) << 2) for x in range(256)]
    return [{"n": len(split), "exact": {k: residual.correct(v, split) for k, v in models.items()}}
            for split in local]
