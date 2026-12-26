"""Second-stage synthesis. Learn a bounded quotient of the parent's error map.
Only train and development rows may select rules. Load transfer data AFTER sealing.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path
import argparse
import hashlib
import json
import re
from tools.autonomy import generic_forge as gf
from tools.autonomy import forge_growth as growth, forge_recombination as rc, forge_probes as probes

EXT_HASH = "e0582e9a6b3f85dbb983c72d95c9a50c3547ad5e895d16ef167e20777d053f1b"
PROTOCOL = "forge-residual-1"
WIDTH_BOUND = 4


def bitmap_rows(p):
    rows = re.findall(r"\{((?:\s*0x[0-9a-fA-F]{2},?){8})\s*\}", p.read_text())
    return [tuple(int(v, 16) for v in line.split(",") if v.strip()) for line in rows]


def transfer(root):
    path = root/"font8x8_ext_latin.h"
    gf.require(path.is_file() and not path.is_symlink() and path.stat().st_size < 20000 and
               hashlib.sha256(path.read_bytes()).hexdigest() == EXT_HASH, "transfer data changed")
    exclude = set(bitmap_rows(root/"font8x8_basic.h"))
    glyphs = sorted(set(bitmap_rows(path))-exclude)
    rows = []
    for glyph in glyphs:
        for y in range(6):
            rows.append([sum(((glyph[y+k]>>x)&7)<<(3*k) for k in range(3))
                         for x in range(6)])
    return len(glyphs), {t.name:t.splits[0] for t in probes.derive("glyph", "grid3", [rows]*3)}


def simple_models(t):
    name = t.name.split("/")[-1]
    grid = t.domain == "grid3"
    n = gf.DOMAIN_SIZE[t.domain]
    length = 9 if grid else 4
    models = {}
    if name.startswith("recover-"):
        k = int(name[-1])
        for i in range(length):
            if i != k:
                v = []
                for x in range(n):
                    a = gf.digits(t.domain, x)
                    a[k] = a[i]
                    v.append(gf.encoded(t.domain, a))
                models["copy/"+str(i)] = v
    elif name.startswith("advance-"):
        m = int(name[-1])
        v = []
        for x in range(n):
            a = gf.digits(t.domain, x)
            v.append(gf.encoded(t.domain, [a[3*(i//3)+min(2, i%3+m)] for i in range(9)]
                        if grid else a[m:]+[a[-1]]*m))
        models["persist"] = v
    else:
        models["identity"] = list(range(n))
    training = t.splits[0]
    name = max(models, key=lambda k:(correct(models[k], training), k))
    counts = defaultdict(Counter)
    for x, y in training:
        counts[x][y] += 1
    lookup = [min(counts[x], key=lambda z:(-counts[x][z], z)) if x in counts else x for x in range(n)]
    return {name:models[name], "lookup":lookup}


def correct(table, rows):
    return sum(table[x] == y for x, y in rows)


def fit(pairs, mask):
    """Choose the most frequent XOR correction in each fibre, require net gain >= 3."""
    blocks = defaultdict(dict)
    for (x, error), weight in pairs.items():
        values = blocks[x&mask]
        values[error] = values.get(error, 0)+weight
    patches = []
    merit = 0
    for key, counts in blocks.items():
        y = min(counts, key=lambda z:(-counts[z], z))
        gain = counts[y]-counts.get(0, 0)
        if gain >= 3:
            merit += gain-2
            patches.append((key, y))
    return merit, tuple(sorted(patches))


def apply(source, mask, patches):
    n = len(source)
    gf.require(n in (256, 512) and type(mask) is int and 0 < mask < n and mask.bit_count() <= WIDTH_BOUND,
               "bad residual selector")
    gf.require(0 < len(patches) <= 2**mask.bit_count(), "bad residual size")
    mapping = {}
    for k, v in patches:
        gf.require(type(k) is int and type(v) is int and k not in mapping and 0 <= k < n
                   and (k&mask) == k and 0 < v < n, "invalid error patch")
        mapping[k] = v
    return [old^mapping.get(x&mask, 0) for x, old in enumerate(source)]


def check_rule(source, mask, patches, result):
    # Independent grouping by equality of selected digit positions.
    indices = [i for i in range(len(source).bit_length()-1) if (mask>>i)&1]
    gf.require(len(result) == len(source), "bad residual arity")
    for i, old in enumerate(source):
        new = old
        for key, delta in patches:
            if all(i//(2**j)%2 == key//(2**j)%2 for j in indices):
                new = old^delta
                break
        gf.require(result[i] == new and 0 <= new < len(source), "residual replay mismatch")


def trial(t, lib, trained, excluded):
    train, dev = t.splits[:2]
    candidates = sorted(lib, key=lambda key:(correct(lib[key], train), key), reverse=True)
    pool = list(dict.fromkeys([trained]+candidates[:4]+["identity"]))
    base = simple_models(t)
    base["v1"] = lib[trained]
    gate = max(correct(v, dev) for v in base.values())
    size = gf.DOMAIN_SIZE[t.domain]
    best = None
    for parent in pool:
        raw = lib[parent]
        pairs = Counter((x, raw[x]^y) for x, y in train)
        before = correct(raw, train)
        for mask in range(1, size):
            if mask.bit_count() > WIDTH_BOUND:
                continue
            gain, patches = fit(pairs, mask)
            merit = before+gain-mask.bit_count()
            rank = (merit, -len(patches), -mask.bit_count(), -mask, parent)
            if not patches or (best and best[0] >= rank):
                continue
            result = apply(raw, mask, patches)
            table = rc.columns(result, rc.WIDTH[t.domain])
            if table in excluded or len(set(result)) < 2:
                continue
            best = rank, mask, patches, parent, result
    if best is None:
        return None
    rank, mask, patches, parent, result = best
    final = correct(result, dev)
    # Requiring a positive margin guards against ties to trivial domain recipes.
    if final-gate < max(2, (len(dev)+99)//100):
        return None
    check_rule(lib[parent], mask, patches, result)
    return {"task":t.name, "parent":parent, "mask":mask, "patches":list(map(list, patches)),
            "dev":[gate, final, len(dev)], "table":result, "domain":t.domain}


def extend(state, lib, tasks):
    records = []
    winners = {}
    v1 = {}
    # t.splits[2] is not accessed by this search.
    for d in rc.WIDTH:
        excluded, _ = rc.legacy(d)
        excluded.update(lib[d].values())
        values = {k:rc.unpack(t, gf.DOMAIN_SIZE[d]) for k, t in lib[d].items()}
        candidates = []
        for t in tasks:
            if t.domain != d:
                continue
            key = growth.selected(lib[d], rc.Examples(d, t.splits[0]))
            v1[t.name] = key
            trial_row = trial(t, values, key, excluded)
            if trial_row:
                candidates.append(trial_row)
        candidates.sort(key=lambda z:(-Fraction(z["dev"][1]-z["dev"][0], z["dev"][2]), z["task"]))
        ids = {}
        for item in candidates:
            table = rc.columns(item["table"], rc.WIDTH[d])
            if table not in ids:
                op = f"residual/{d}/{len(ids)+1:02d}"
                ids[table] = op
                records.append(dict(item, id=op))
            winners[item["task"]] = ids[table]
    return {"algorithm":PROTOCOL, "parent":state["history"][-1]["digest"], "selected_v1":v1,
            "routing":winners, "operators":records, "task_count":len(tasks)}


def install(root, lib):
    for op in root["operators"]:
        d = op["domain"]
        gf.require(op["id"] not in lib[d], "duplicate id")
        source = rc.unpack(lib[d][op["parent"]], gf.DOMAIN_SIZE[d])
        check_rule(source, op["mask"], op["patches"], op["table"])
        lib[d][op["id"]] = rc.columns(op["table"], rc.WIDTH[d])


def evaluation(sealed, lib, tasks, data):
    count, new = transfer(data)
    scores = []
    for t in tasks:
        lookup = lib[t.domain]
        v1 = sealed["selected_v1"][t.name]
        k = sealed["routing"].get(t.name, v1)
        base = simple_models(t)
        for name, op in [("v1", v1), ("selected", k)]:
            base[name] = rc.unpack(lookup[op], gf.DOMAIN_SIZE[t.domain])
        def score(rows):
            return {"n":len(rows), **{tag:correct(v, rows) for tag, v in base.items()}}
        scores.append({"task":t.name, "selected":k, "test":score(t.splits[2]),
                       "transfer":score(new[t.name]) if t.name in new else None})
    return {"sealed":gf.digest(sealed), "external_glyphs":count, "external_sha256":EXT_HASH, "scores":scores}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path, default=Path("external"))
    parser.add_argument("--parents", type=Path, default=Path("docs/autonomy"))
    parser.add_argument("--base", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--verify", action="store_true")
    a = parser.parse_args()
    gf.require(a.verify or not a.output.exists(), "use a fresh directory")
    tasks = probes.tasks(a.data)
    state = growth.read_state(a.base/"state.json")
    previous, lib, roots = growth.experiment(*growth.parents(a.parents), tasks, len(state["history"]), state)
    growth.compare(state, previous)
    extension = extend(state, lib, tasks)
    if a.verify:
        growth.compare(extension, growth.read_state(a.output/"operators.json"))
    else:
        a.output.mkdir(parents=True, exist_ok=False)
        gf.save(a.output/"operators.json", extension)
    install(extension, lib)
    scored = evaluation(extension, lib, tasks, a.data)
    if a.verify:
        growth.compare(scored, growth.read_state(a.output/"transfer.json"))
    else:
        gf.save(a.output/"transfer.json", scored)
    print(json.dumps({"new_maps":len(extension["operators"]), "admitted_uses":extension["routing"],
                      "heldout_glyphs":scored["external_glyphs"], "sealed":scored["sealed"]}))


if __name__ == "__main__":
    main()
