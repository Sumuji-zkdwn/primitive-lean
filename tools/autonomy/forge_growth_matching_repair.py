"""Re-enter exact assignment witnesses when a branch removes candidate edges."""
from collections import Counter
from hashlib import sha256
from itertools import chain

from tools.autonomy import forge_growth_incremental_support as incremental
from tools.autonomy import forge_growth_lazy_support as lazy
from tools.autonomy import forge_growth_shared_support as shared
from tools.autonomy import generic_forge as gf

REFERENCE = "https://www.csplib.org/Problems/prob067/"
FAMILIES = ((2, 3), (2, 4))
ORDERS = 8


def latin_histories(a, b):
    """Generate only changed row/column domains as independent clues are exposed."""
    size = a * b
    full = (1 << size) - 1
    rows = tuple(tuple(r * size + c for c in range(size)) for r in range(size))
    units = rows + tuple(zip(*rows))
    histories = {}
    for seed in range(ORDERS):
        def order(label, count):
            return sorted(range(count), key=lambda i: sha256(
                f"forge-latin/v1/{a}/{b}/{seed}/{label}/{i}".encode()).digest())

        x, y, symbols = (order(label, size) for label in ("row", "column", "symbol"))
        solution = [1 << symbols[((r // b + c // b) % a) * b + (r + c) % b]
                    for r in x for c in y]
        fixed = [0] * (size * size)
        used_rows, used_cols = [0] * size, [0] * size
        paths = [[(full,) * size] for _ in units]
        for cell in order("clue", size * size)[:size * size // 2]:
            row, col = divmod(cell, size)
            bit = fixed[cell] = solution[cell]
            used_rows[row] |= bit
            used_cols[col] |= bit
            candidates = [v or (full & ~(used_rows[i // size] | used_cols[i % size]))
                          for i, v in enumerate(fixed)]
            for path, unit in zip(paths, units):
                state = tuple(candidates[i] for i in unit)
                if state != path[-1]:
                    path.append(state)
        histories.update(dict.fromkeys(map(tuple, paths)))
    return tuple(histories)


def advance(rows, full, stats, previous=None, *, affected_rows=None):
    """Return immutable domains, exact support and a witness for one search node."""
    old_rows, old_support, owner = previous or (None, None, None)

    def solve(narrowed):
        nonlocal owner
        stats["solver_calls"] += 1
        stats["edges_sent_to_solver"] += sum(row.bit_count() for row in narrowed)
        owner = incremental.perfect_matching(narrowed, full, stats, owner)
        if owner is None:
            return (0,) * len(narrowed)
        if old_support is None or affected_rows is None:
            return incremental.cycle_support(narrowed, owner, stats)
        active = affected_rows(narrowed, old_support)
        stats["reused_cycle_rows"] += len(narrowed) - len(active)
        return incremental.cycle_support(narrowed, owner, stats, active=active, prior_support=old_support)

    support = (solve(rows) if old_rows is None else
               incremental.narrow_support(rows, old_rows, old_support, solve, stats))
    return rows, support, owner if any(support) else None


def evaluate(histories, full, stats, *, affected_rows=None):
    """Carry exact support and a perfect matching along each deletion-only path."""
    results = []
    for history in histories:
        previous = None
        for rows in history:
            previous = advance(rows, full, stats, previous, affected_rows=affected_rows)
            results.append(previous[1])
    return results


def experiment(parent, previous):
    decision, domain = lazy.prepare_dispatch(parent)
    gf.require(parent["table_sha256"] == previous["parent_classifier_sha256"]
               and domain == previous["minor_domain"], "incremental support parent does not replay")
    cohorts = {}
    for a, b in FAMILIES:
        full = (1 << (a * b)) - 1
        histories = latin_histories(a, b)
        snapshots = tuple(chain.from_iterable(histories))
        oracle = {rows: lazy.oracle(rows, full)[0] for rows in dict.fromkeys(snapshots)}
        expected = [oracle[rows] for rows in snapshots]
        counts = {}
        tables = set()
        for policy in ("repair", "cold", "support_only", "learned", "parent_removed", "packed"):
            stats = Counter()
            if policy == "repair":
                actual = evaluate(histories, full, stats)
            else:
                def cofactor(rows, available, stats):
                    dispatch = "lazy" if policy == "learned" else policy
                    return shared.shared_support(rows, available,
                                                 lambda graph: decision(graph, dispatch, stats), stats)

                support = incremental.alternating_support if policy in ("cold", "support_only") else cofactor
                actual = incremental.evaluate(histories, full, support, policy != "cold", stats)
            gf.require(actual == expected, f"Latin-square support disagrees with suffix oracle: {policy}")
            tables.add(tuple(actual))
            counts[policy] = dict(stats, exact_snapshots=len(actual))
        cohorts[str(a * b)] = {
            "histories_sha256": gf.digest(histories), "support_sha256": gf.digest(expected),
            "distinct_histories": len(histories), "distinct_graphs": len(oracle),
            "distinct_output_tables": len(tables), "solvers": counts,
        }
    return {"source": {"reference": REFERENCE, "families": [list(pair) for pair in FAMILIES],
                       "clue_orders_per_family": ORDERS, "max_revealed_fraction": "1/2"},
            "parent_classifier_sha256": parent["table_sha256"], "minor_domain": domain,
            "cohorts": cohorts}
