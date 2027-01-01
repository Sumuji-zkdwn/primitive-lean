"""Keep the parent's exact assignment state available to every search branch."""
from collections import Counter
from functools import cache
from itertools import pairwise

from tools.autonomy import forge_growth_incremental_support as incremental
from tools.autonomy import forge_growth_lazy_support as lazy
from tools.autonomy import forge_growth_local_support as local
from tools.autonomy import forge_growth_matching_repair as repair
from tools.autonomy import forge_growth_shared_support as shared
from tools.autonomy import generic_forge as gf

REFERENCE = "https://www.csplib.org/Problems/prob007/"
SIZES = (7, 8)


def interval_tree(size):
    """Branch on the first two and last two values without using a propagator."""
    positions = (0, 1, size - 1, size - 2)

    def build(values, available, depth):
        domains = [(v,) if v is not None else available for v in values]
        rows = tuple(sum(1 << (d - 1) for d in {abs(a - b) for a in left for b in right} - {0})
                     for left, right in pairwise(domains))
        if depth == len(positions):
            return rows, ()
        children = []
        for value in available:
            updated = list(values)
            updated[positions[depth]] = value
            children.append(build(updated, tuple(v for v in available if v != value), depth + 1))
        return rows, tuple(children)

    return build([None] * size, tuple(range(size)), 0)


def snapshots(tree):
    rows, children = tree
    yield rows
    for child in children:
        yield from snapshots(child)


def evaluate(tree, full, stats, *, affected_rows=None):
    """Traverse depth-first, restoring the parent instead of using the last sibling."""
    outputs = []

    def visit(node, previous, depth):
        rows, children = node
        state = repair.advance(rows, full, stats, previous, affected_rows=affected_rows)
        outputs.append(state[1])
        stats["peak_checkpoints"] = max(stats["peak_checkpoints"], depth)
        stats["sibling_restores"] += max(0, len(children) - 1)
        for child in children:
            visit(child, state, depth + 1)

    visit(tree, None, 1)
    return outputs


def evaluate_baseline(tree, full, stats, support, *, reuse=False, memoize=False):
    outputs = []

    def solve(rows):
        stats["solver_calls"] += 1
        stats["edges_sent_to_solver"] += sum(row.bit_count() for row in rows)
        return support(rows, full, stats)

    solve_current = cache(solve) if memoize else solve

    def visit(node, previous, depth):
        rows, children = node
        exact = (incremental.narrow_support(rows, *previous, solve_current, stats)
                 if reuse and previous is not None else solve_current(rows))
        outputs.append(exact)
        if reuse:
            stats["peak_checkpoints"] = max(stats["peak_checkpoints"], depth)
        for child in children:
            visit(child, (rows, exact) if reuse else None, depth + 1)

    visit(tree, None, 1)
    if memoize:
        info = solve_current.cache_info()
        stats["memo_hits"] += info.hits
        stats["memo_entries"] = max(stats["memo_entries"], info.currsize)
    return outputs


def experiment(parent, previous):
    decision, domain = lazy.prepare_dispatch(parent)
    gf.require(parent["table_sha256"] == previous["parent_classifier_sha256"]
               and domain == previous["minor_domain"], "local support parent does not replay")
    cohorts = {}
    for size in SIZES:
        full = (1 << (size - 1)) - 1
        tree = interval_tree(size)
        graphs = tuple(snapshots(tree))
        exact = {rows: lazy.oracle(rows, full)[0] for rows in dict.fromkeys(graphs)}
        expected = [exact[rows] for rows in graphs]
        counts = {}
        tables = set()
        policies = ("local_cycles", "full_cycles", "support_only", "cold", "memo",
                    "lazy", "parent_removed", "packed")
        for policy in policies:
            stats = Counter()
            if policy in ("local_cycles", "full_cycles"):
                active = local.affected_rows if policy == "local_cycles" else None
                actual = evaluate(tree, full, stats, affected_rows=active)
            else:
                def cofactor(rows, available, stats):
                    return shared.shared_support(rows, available,
                                                 lambda graph: decision(graph, policy, stats), stats)

                solver = incremental.alternating_support if policy in ("support_only", "cold", "memo") else cofactor
                actual = evaluate_baseline(tree, full, stats, solver, reuse=policy not in ("cold", "memo"),
                                           memoize=policy == "memo")
            gf.require(actual == expected, f"interval support disagrees with suffix oracle: {policy}")
            tables.add(tuple(actual))
            counts[policy] = dict(stats, exact_snapshots=len(actual))
        cohorts[str(size)] = {
            "tree_sha256": gf.digest(tree), "support_sha256": gf.digest(expected),
            "distinct_graphs": len(exact), "distinct_output_tables": len(tables),
            "distinct_infeasible_graphs": sum(not any(support) for support in exact.values()),
            "solvers": counts,
        }
    return {"source": {"reference": REFERENCE, "sizes": list(SIZES), "fixed_positions": "first and last two"},
            "parent_classifier_sha256": parent["table_sha256"], "minor_domain": domain, "cohorts": cohorts}
