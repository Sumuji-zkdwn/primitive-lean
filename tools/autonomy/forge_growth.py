"""Replayable heterogeneous rule growth on the actual Generic + Meta Forge roots.

Runs as python3 -m tools.autonomy.forge_growth. Production is read-only.
"""
import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path

from tools.autonomy import generic_forge as gf, meta_forge as mf
from tools.autonomy import forge_promotion as promotion
from tools.autonomy import forge_recombination as rc, forge_probes as probes

GEN = "fb252bfd6329caea538c8d66793d028ab3fd3487"
META = "63ff41847a63afad8c60d4de6aa182aea48e3034"
MAIN = "0fa6917fec5a6821d37263d41175fd4e262cb708"
STATE = ("32888449dbf871d66b0d4b34d518f5d422364b7a442dc168b1f74712dd7af0cc",
         "bc688235972f376e4b18c4e8c13eb498fad67cd427dfd2f3504912a70d71b786")
BUDGET = 16
SCHEMA = "forge-growth-1"
WIDTHS = (12, 24)
LIMIT = 1_800_000


def parents(directory):
    paths = [directory/(s+"-forge-state.json") for s in ("generic", "meta")]
    g, m = gf.read(paths[0]), mf.load(paths[1])
    for p, expected in zip(paths, STATE):
        gf.require(hashlib.sha256(p.read_bytes()).hexdigest() == expected, "pinned parent drift")
    promotion.validate_inputs(g, m)
    stopped = [gf.plan(g, "2026-12-22", MAIN)["reason"], mf.plan(m, "2026-12-22", MAIN)["reason"]]
    gf.require(stopped == ["SAFETY_BUDGET_REACHED", "VERIFIED_RULE_LIMIT"], "unexpected base")
    return g, m, stopped


def header(g, m, stopped, tasks):
    manifest = [{"name":t.name, "domain":t.domain, "fit":gf.digest(t.splits[0]),
                 "dev":gf.digest(t.splits[1])} for t in tasks]
    return {"schema":SCHEMA, "algorithm":rc.CODE, "main":MAIN, "generic":GEN, "meta":META,
            "counts":[len(g["receipts"]), len(m["rules"])], "stops":stopped,
            "source_digests":list(STATE), "tasks":manifest, "limits":[BUDGET, list(WIDTHS)],
            "control": "isolated-python-enumeration-no-lean-admission"}


def grow_one(d, tasks, lib, legacy, meta, covered):
    measured = 0
    for width in WIDTHS:
        admitted = []
        for name, (train, dev) in tasks.items():
            if name in covered:
                continue
            candidate, n = rc.proposals(d, train, dev, lib, legacy, meta, width)
            measured += n
            if candidate is None:
                continue
            old, new, count = candidate["dev"]
            key = (Fraction(new-old, count), Fraction(new, count), name)
            admitted.append((key, dict(candidate, task=name)))
        if admitted:
            result = max(admitted, key=lambda row:row[0])[1]
            return dict(result, pool_width=width, eligible=len(admitted), evaluations=measured)
    return {"domain":d, "stop": "NO_IMPROVEMENT_IN_TESTED_POOLS", "evaluations":measured}


def step(d, proposal, lib, legacy, meta, covered, index):
    if "stop" in proposal:
        return proposal
    t = proposal.pop("table_bits")
    a, b = proposal["parents"]
    rule = tuple(proposal["rule"])
    gf.require(t not in legacy and t not in lib.values(), "not a new map")
    gf.require(rc.apply(rule, lib[a], lib[b], (1<<gf.DOMAIN_SIZE[d])-1) == t, "bad table")
    cert = rc.check(d, rule, lib[a], lib[b], t)
    # A replayable intervention on a parent, not just a syntactic reference.
    ones = (1<<gf.DOMAIN_SIZE[d])-1
    intervention = {}
    for name in (a, b):
        if name.startswith("new/"):
            alt = rc.apply(rule, lib["identity" if a == name else a],
                           lib["identity" if b == name else b], ones)
            intervention[name] = reduce_changes(alt, t)
    name = f"new/{d}/{index:02d}"
    lib[name] = t
    covered.add(proposal["task"])
    meta.setdefault(rule, name)
    return dict(proposal, id=name, verification=cert, replace_parent_by_identity=intervention)


def reduce_changes(a, b):
    diff = 0
    for x, y in zip(a, b):
        diff |= x^y
    return diff.bit_count()


def compare(actual, expected):
    gf.require(gf.canonical(actual) == gf.canonical(expected), "replay mismatch")


def experiment(g, m, stops, tasks, rounds, previous=None):
    gf.require(type(rounds) is int and 1 <= rounds <= BUDGET, "round budget")
    base = header(g, m, stops, tasks)
    if previous is not None:
        gf.require(type(previous) is dict and set(previous) == {"header", "reach", "history", "stop"},
                   "unknown state schema")
        compare(base, previous["header"])
        gf.require(1 <= len(previous["history"]) <= rounds, "invalid parent depth")
    libs, roots, rules, examples, spans, reach = {}, {}, {}, {}, {}, {}
    for d in rc.WIDTH:
        libs[d] = rc.roots(d, g, m)
        roots[d] = libs[d].copy()
        spans[d], hist = rc.legacy(d)
        gf.require(set(libs[d].values()) <= spans[d], "invalid root table")
        reach[d] = {"roots":len(libs[d]), "old_words_union_by_length":hist}
        rules[d] = {}
        examples[d] = {t.name:tuple(rc.Examples(d, s) for s in t.splits[:2])
                     for t in tasks if t.domain == d}
    prev_hash = gf.digest([base, reach])
    history = []
    covered = set()
    for r in range(1, rounds+1):
        rows = []
        for d in rc.WIDTH:
            p = grow_one(d, examples[d], libs[d], spans[d], rules[d], covered)
            rows.append(step(d, p, libs[d], spans[d], rules[d], covered, r))
        entry = {"round":r, "previous":prev_hash, "rows":rows}
        prev_hash = gf.digest(entry)
        entry["digest"] = prev_hash
        history.append(entry)
        if previous and r <= len(previous["history"]):
            compare(entry, previous["history"][r-1])
        if all("stop" in row for row in rows):
            break
    stopped = all("stop" in row for row in history[-1]["rows"])
    state = {"header":base, "reach":reach, "history":history,
           "stop": "POOL_EXHAUSTED" if stopped else "ROUND_BUDGET"}
    if previous:
        n = len(previous["history"])
        gf.require(len(history) >= n, "cannot replay previous history")
        compare(reach, previous["reach"])
        prev_stop = all("stop" in v for v in history[n-1]["rows"])
        compare(previous["stop"], "POOL_EXHAUSTED" if prev_stop else "ROUND_BUDGET")
    return state, libs, roots


def selected(library, train):
    return max(library, key=lambda k:(train.score(train.expand(library[k])), k))


def report(state, libs, roots, tasks):
    # First use of test labels occurs after the complete growth trajectory is sealed.
    output = []
    by_task = {r["task"]:r for step in state["history"] for r in step["rows"] if "id" in r}
    for t in tasks:
        d = t.domain
        x, _, y = t.splits
        train = rc.Examples(d, x)
        test = rc.Examples(d, y)
        old = selected(roots[d], train)
        current = selected(libs[d], train)
        original = by_task.get(t.name)
        scores = probes.baselines(x, y)
        def evaluate(k):
            return test.score(test.expand(libs[d][k]))[0]
        scores.update({"roots":evaluate(old), "expanded":evaluate(current)})
        if original:
            scores["at_acceptance"] = evaluate(original["id"])
        output.append({"name":t.name, "n":test.n, "test_digest":gf.digest(y),
                       "selected":current, "original":old, "created_for_task":bool(original),
                       "correct":scores})
    return {"history_tip":state["history"][-1]["digest"],
            "count":len(by_task), "tasks":output,
            "limits": "Descriptive locked-split measurements. No customer demand, revenue or Lean proof inferred."}


def read_state(path):
    gf.require(path.is_file() and not path.is_symlink() and path.stat().st_size < LIMIT,
               "bad checkpoint file")
    return json.loads(path.read_text(), object_pairs_hook=gf.unique_json)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("action", choices=("grow", "verify", "apply"))
    p.add_argument("--parents", type=Path, default=Path("docs/autonomy"))
    p.add_argument("--data", type=Path, default=Path("external"))
    p.add_argument("--extra", type=Path)
    p.add_argument("--previous", type=Path)
    p.add_argument("--output", type=Path)
    p.add_argument("--rounds", type=int)
    p.add_argument("--operator")
    p.add_argument("--value", type=int)
    a = p.parse_args()
    if a.action == "grow":
        gf.require(a.output is not None and not a.output.exists() and not a.output.is_symlink(),
                   "supply a new output directory")
        gf.require(a.rounds is not None and 1 <= a.rounds <= BUDGET, "explicit --rounds needed")
    else:
        gf.require(a.previous is not None and a.rounds is None, "expected --previous only")
    previous = read_state(a.previous) if a.previous else None
    prior = len(previous["history"]) if previous else 0
    if a.action == "grow" and previous:
        gf.require(prior < a.rounds and previous["stop"] == "ROUND_BUDGET",
                   "growth must extend a non-exhausted checkpoint")
    tasks = probes.tasks(a.data, a.extra)
    state, lib, roots = experiment(*parents(a.parents), tasks, a.rounds or prior, previous)
    if a.action in ("verify", "apply"):
        compare(state, previous)
    if a.action == "apply":
        names = [d for d in lib if a.operator in lib[d]]
        gf.require(len(names) == 1 and a.value is not None and
                   0 <= a.value < gf.DOMAIN_SIZE[names[0]], "expected new operator ID and in-range input")
        d = names[0]
        print(json.dumps({"domain":d, "operator":a.operator, "input":a.value,
                          "output":rc.unpack(lib[d][a.operator], gf.DOMAIN_SIZE[d])[a.value]}))
        return
    result = report(state, lib, roots, tasks)
    if a.action == "grow":
        if previous:
            gf.require(result["count"] > sum("id" in v for b in previous["history"] for v in b["rows"])
                       or state["stop"] == "POOL_EXHAUSTED", "nothing new")
        gf.require(len(json.dumps(state, indent=2).encode()) < LIMIT, "state budget")
        a.output.mkdir(parents=True, exist_ok=False)
        gf.save(a.output/"state.json", state)
        gf.save(a.output/"report.json", result)
    elif a.action == "verify":
        compare(result, read_state(a.previous.with_name("report.json")))
    print(json.dumps({"action":a.action, "rounds":len(state["history"]), "operators":result["count"],
                      "tip":result["history_tip"], "stop":state["stop"]}))


if __name__ == "__main__":
    main()
