"""Optional post-hoc benchmark with a wider legacy reference. Requires NumPy."""
from collections import Counter
from pathlib import Path
from itertools import islice
import argparse
import json

import numpy as np
from tools.autonomy import generic_forge as gf, forge_recombination as rc
from tools.autonomy import forge_growth as growth, forge_probes as probes


def reference(task):
    # Copy a neighbouring known symbol into a missing position or repeat the last
    # available reading for all unknown future samples. Fit the neighbour on train.
    name = task.name.split("/")[-1]
    width = 1 if task.domain == "grid3" else 2
    n = 9 if width == 1 else 4
    fs = {}
    if name.startswith("recover-"):
        k = int(name[-1])
        for j in range(n):
            if j != k:
                mask = (1<<width)-1
                fs[f"copy-{j}"] = lambda x, j = j: (x & ~(mask<<(width*k))) | (((x>>(j*width))&mask)<<(k*width))
    elif name.startswith("advance-"):
        step = int(name[-1])
        def persist(x):
            v = gf.digits(task.domain, x)
            if width == 1:
                y = [v[(i//3)*3+min(i%3+step, 2)] for i in range(9)]
            else:
                y = v[step:]+v[-1:]*step
            return gf.encoded(task.domain, y)
        fs["persist"] = persist
    if not fs:
        return None
    pick = max(fs, key=lambda k: (sum(fs[k](x) == y for x, y in task.splits[0]), k))
    return {"method":pick, "correct":sum(fs[pick](x) == y for x, y in task.splits[2])}


def compare_words(d, items, state):
    # Per-input histogram over true outputs for fast exhaustive exact-match counts.
    n = gf.DOMAIN_SIZE[d]
    weights = []
    for t in items:
        mats = []
        for split in (t.splits[0], t.splits[2]):
            m = np.zeros((n, n), dtype=np.uint16)
            for x, y in split:
                m[x, y] += 1
            idx = np.flatnonzero(m.sum(axis=1))
            mats.append((idx, m))
        weights.append(mats)
    all_maps, counts = rc.legacy(d)
    growth.compare(counts, state["reach"][d]["old_words_union_by_length"])
    best = [(-1, -1, -1)]*len(items)
    upper = [0]*len(items)
    for r in state["history"]:
        for row in r["rows"]:
            if row["domain"] == d and "id" in row:
                f = rc.columns(row["verification"]["table"], rc.WIDTH[d])
                gf.require(f not in all_maps, "legacy duplicate")
    it = iter(sorted(all_maps))
    offset = 0
    while True:
        block = list(islice(it, 2048))
        if not block: break
        maps = np.zeros((len(block), n), dtype=np.uint16)
        for j in range(rc.WIDTH[d]):
            data = b''.join(t[j].to_bytes(n//8, "little") for t in block)
            planes = np.unpackbits(np.frombuffer(data, dtype=np.uint8), bitorder="little")
            maps |= planes.reshape(-1, n).astype(np.uint16)<<j
        for i, matrices in enumerate(weights):
            train, test = [m[idx, maps[:, idx]].sum(axis=1) for idx, m in matrices]
            k = int(train.argmax())
            # No test labels in training selection. Ascending tuple order for ties.
            if int(train[k]) > best[i][0]:
                best[i] = (int(train[k]), int(test[k]), offset+k)
            # Diagnostic only. Strongest possible old word on test, including ties.
            upper[i] = max(upper[i], int(test.max()))
        offset += len(block)
    return {t.name: {"train_champion_test":best[i][1], "test_oracle_only":upper[i],
                     "simple_rule":reference(t)} for i, t in enumerate(items)}


def run(path, data):
    state = growth.read_state(path/"state.json")
    result = growth.read_state(path/"report.json")
    growth.compare(result["history_tip"], state["history"][-1]["digest"])
    tasks = probes.tasks(data)
    rows = {}
    for d in rc.WIDTH:
        rows.update(compare_words(d, [t for t in tasks if t.domain == d], state))
    for t in result["tasks"]:
        row = rows[t["name"]]
        row.update({"n":t["n"], "learned":t["correct"]["expanded"],
                    "lookup":t["correct"]["empirical_lookup"], "roots":t["correct"]["roots"],
                    "simple":row["simple_rule"]["correct"]})
        row["max_reference"] = max(row[k] for k in ("simple", "lookup", "roots", "train_champion_test"))
    summary = {}
    for key in ("roots", "train_champion_test", "test_oracle_only", "lookup", "simple", "max_reference"):
        tally = Counter("win" if row["learned"] > row[key] else "loss" if row["learned"] < row[key]
                      else "tie" for row in rows.values())
        summary[key] = {v:tally[v] for v in ("win", "tie", "loss")}
    return {"history_tip":result["history_tip"], "scores":rows, "summary":summary,
            "warning": "The per-task test oracle and max_reference use test labels. Diagnostics only."}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path)
    parser.add_argument("--data", type=Path, default=Path("external"))
    a = parser.parse_args()
    out = run(a.path, a.data)
    dest = a.path/"audit.json"
    if dest.exists():
        growth.compare(growth.read_state(dest), out)
    else:
        with dest.open("x") as f:
            json.dump(out, f, indent=2, sort_keys=True)
    print(json.dumps(out["summary"]))
