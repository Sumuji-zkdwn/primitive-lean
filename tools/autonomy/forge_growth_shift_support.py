"""Transfer branch-local assignment support to schedules with spare workers."""
from collections import Counter
from hashlib import sha256
from itertools import chain

from tools.autonomy import forge_growth_branch_support as branch
from tools.autonomy import forge_growth_incremental_support as incremental
from tools.autonomy import forge_growth_local_support as local
from tools.autonomy import forge_growth_lazy_support as lazy
from tools.autonomy import generic_forge as gf

REFERENCE = "https://atcoder.jp/contests/awc0013/tasks/awc0013_e"
SIZES = ((6, 9), (8, 12))
SCENARIOS = 16
MAX_ABSENCES = 2
DENSITIES = (3, 5)


def shift_tree(shifts, workers, scenario):
    """Vary availability and enumerate every set of at most two absences."""
    density = DENSITIES[scenario % len(DENSITIES)]
    rows = tuple(sum(1 << worker for worker in range(workers)
                     if sha256(f"forge-shift/v1/{shifts}/{workers}/{scenario}/{slot}/{worker}"
                               .encode()).digest()[0] % 8 < density)
                 for slot in range(shifts))

    def build(domains, first, remaining):
        children = tuple(build(tuple(mask & ~(1 << worker) for mask in domains),
                               worker + 1, remaining - 1)
                         for worker in range(first, workers)) if remaining else ()
        return domains, children

    return build(rows, 0, MAX_ABSENCES)


def pad_tree(tree, full):
    """Reduce injection to a square matching with unrestricted dummy rows."""
    rows, children = tree
    return (rows + (full,) * (full.bit_count() - len(rows)),
            tuple(pad_tree(child, full) for child in children))


def evaluate(trees, full, shifts, policy):
    stats = Counter()

    def solve(tree):
        if policy in ("cold", "support_only", "memo"):
            return branch.evaluate_baseline(tree, full, stats, incremental.alternating_support,
                                            reuse=policy == "support_only", memoize=policy == "memo")
        if policy == "padded":
            return [result[:shifts] for result in branch.evaluate(
                tree, full, stats, affected_rows=local.affected_rows)]
        return branch.evaluate(tree, full, stats,
                               affected_rows=local.affected_rows if policy == "local" else None)

    outputs = list(chain.from_iterable(map(solve, trees)))
    return outputs, dict(stats, exact_snapshots=len(outputs))


def experiment():
    cohorts = {}
    for shifts, workers in SIZES:
        full = (1 << workers) - 1
        trees = tuple(shift_tree(shifts, workers, scenario) for scenario in range(SCENARIOS))
        graphs = tuple(chain.from_iterable(map(branch.snapshots, trees)))
        exact = {rows: lazy.oracle(rows, full)[0] for rows in dict.fromkeys(graphs)}
        expected = [exact[rows] for rows in graphs]
        padded = tuple(pad_tree(tree, full) for tree in trees)
        tables = set()
        counts = {}
        for policy in ("local", "full", "cold", "support_only", "memo", "padded"):
            actual, counts[policy] = evaluate(padded if policy == "padded" else trees, full, shifts, policy)
            gf.require(actual == expected, f"shift support disagrees with suffix oracle: {policy}")
            tables.add(tuple(actual))
        cohorts[f"{shifts}x{workers}"] = {
            "trees_sha256": gf.digest(trees), "support_sha256": gf.digest(expected),
            "distinct_graphs": len(exact), "distinct_output_tables": len(tables),
            "distinct_infeasible_graphs": sum(not any(support) for support in exact.values()),
            "solvers": counts,
        }
    return {"source": {"reference": REFERENCE, "sizes": [list(size) for size in SIZES],
                       "scenarios_per_size": SCENARIOS, "max_absences": MAX_ABSENCES,
                       "density_eighths": list(DENSITIES)}, "cohorts": cohorts}
