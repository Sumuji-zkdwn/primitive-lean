"""Reuse certified assignment support along deletion-only search paths."""
from collections import Counter
from hashlib import sha256

from tools.autonomy import forge_growth_lazy_support as lazy
from tools.autonomy import forge_growth_shared_support as shared
from tools.autonomy import generic_forge as gf
from tools.autonomy.forge_growth_certified_support import edges

REFERENCE = "https://www.csplib.org/Problems/prob054/"
SIZES = (8, 9)
WALKS = 64
PLACEMENTS = 5


def narrow_support(rows, previous_rows, previous_support, solve, stats):
    """Propagate exact support on the same vertices after edge deletion."""
    gf.require(len(rows) == len(previous_rows) == len(previous_support)
               and all(new & ~old == 0 for new, old in zip(rows, previous_rows)),
               "support re-entry requires edge deletions on the same rows")
    # A new matching is also an old matching, so it uses only old supported edges.
    narrowed = tuple(row & support for row, support in zip(rows, previous_support))
    stats["discarded_before_search"] += sum((row ^ kept).bit_count()
                                           for row, kept in zip(rows, narrowed))
    if narrowed == previous_support:
        stats["reused_support"] += 1
        return previous_support
    if not all(narrowed):
        stats["empty_row_shortcuts"] += 1
        return (0,) * len(rows)
    return solve(narrowed)


def queen_histories(size):
    """Walk partial placements without consulting any support or solution oracle."""
    full = (1 << size) - 1
    histories = {}
    for seed in range(WALKS):
        rows = (full,) * size
        history = [rows]
        for row in range(PLACEMENTS):
            if not rows[row]:
                break
            col = min((bit.bit_length() - 1 for bit in edges(rows[row])),
                      key=lambda col: sha256(f"forge-queens/v1/{size}/{seed}/{row}/{col}".encode()).digest())
            next_rows = list(rows)
            next_rows[row] = 1 << col
            for other in range(row + 1, size):
                distance = other - row
                forbidden = sum(1 << c for c in (col - distance, col, col + distance) if 0 <= c < size)
                next_rows[other] &= ~forbidden
            rows = tuple(next_rows)
            history.append(rows)
        histories.setdefault(tuple(history), None)
    return tuple(histories)


def perfect_matching(rows, full, stats, previous=None):
    """Match every row, optionally retaining surviving witness edges."""
    owner = [-1] * full.bit_length()
    assigned = 0
    if previous is not None:
        for col, row in enumerate(previous):
            if row >= 0 and rows[row] & (1 << col):
                owner[col] = row
                assigned |= 1 << row
        stats["retained_matching_edges"] += assigned.bit_count()
    seen = 0

    def augment(row):
        nonlocal seen
        for bit in edges(rows[row] & (full ^ seen)):
            if bit & seen:
                continue
            seen |= bit
            stats["augment_edge_visits"] += 1
            col = bit.bit_length() - 1
            if owner[col] == -1 or augment(owner[col]):
                owner[col] = row
                return True
        return False

    for row in range(len(rows)):
        if assigned & (1 << row):
            continue
        seen = 0
        if not augment(row):
            return None
    return tuple(owner)


def cycle_support(rows, owner, stats, *, active=None, prior_support=None):
    """Find edges on cycles or on paths ending at a free column."""
    active = range(len(rows)) if active is None else active
    free = sum(1 << col for col, row in enumerate(owner) if row < 0) if len(owner) > len(rows) else 0
    sink = 1 << len(rows) if free else 0
    reachable = [0] * len(rows)
    if free:
        # An unowned column has owner -1, which indexes this terminal entry.
        reachable.append(sink)
    for row in active:
        reachable[row] = sum(1 << owner[bit.bit_length() - 1] for bit in edges(rows[row] & ~free))
        if rows[row] & free:
            reachable[row] |= sink
    for pivot in active:
        for row in active:
            stats["reachability_checks"] += 1
            if reachable[row] & (1 << pivot):
                reachable[row] |= reachable[pivot]
    support = [0] * len(rows) if prior_support is None else list(prior_support)
    for row in active:
        destinations = (1 << row) | sink
        support[row] = sum(bit for bit in edges(rows[row])
                           if reachable[owner[bit.bit_length() - 1]] & destinations)
    return tuple(support)


def alternating_support(rows, full, stats):
    """Exact all-different filtering via one row-saturating matching."""
    owner = perfect_matching(rows, full, stats)
    return cycle_support(rows, owner, stats) if owner is not None else (0,) * len(rows)


def evaluate(histories, full, support, incremental, stats):
    outputs = []

    def solve(rows):
        stats["solver_calls"] += 1
        stats["edges_sent_to_solver"] += sum(row.bit_count() for row in rows)
        return support(rows, full, stats)

    for history in histories:
        previous_rows = previous_support = None
        for rows in history:
            actual = (narrow_support(rows, previous_rows, previous_support, solve, stats)
                      if incremental and previous_rows is not None else solve(rows))
            outputs.append(actual)
            previous_rows, previous_support = rows, actual
    return outputs


def experiment(parent, previous):
    decision, domain = lazy.prepare_dispatch(parent)
    gf.require(parent["table_sha256"] == previous["parent_classifier_sha256"]
               and domain == previous["minor_domain"], "shared support parent does not replay")
    configurations = (
        ("shared_lazy", "lazy", False),
        ("incremental_lazy", "lazy", True),
        ("incremental_parent_removed", "parent_removed", True),
        ("incremental_packed", "packed", True),
        ("alternating_cycles", None, False),
        ("incremental_alternating", None, True),
    )
    cohorts = {}
    source = {"reference": REFERENCE, "walk_seeds_per_size": WALKS, "placement_limit": PLACEMENTS}
    for size in SIZES:
        histories = queen_histories(size)
        full = (1 << size) - 1
        distinct = {rows for history in histories for rows in history}
        oracle = {rows: lazy.oracle(rows, full)[0] for rows in distinct}
        expected = [oracle[rows] for history in histories for rows in history]
        counts = {}
        tables = set()
        for name, policy, incremental in configurations:
            stats = Counter()
            if policy is not None:
                def support(rows, available, stats):
                    return shared.shared_support(rows, available,
                                                 lambda graph: decision(graph, policy, stats), stats)
            else:
                support = alternating_support
            actual = evaluate(histories, full, support, incremental, stats)
            gf.require(actual == expected, f"queen support disagrees with suffix oracle: {name}")
            tables.add(tuple(actual))
            counts[name] = dict(stats, exact_snapshots=len(actual))
        cohorts[str(size)] = {
            "histories_sha256": gf.digest(histories),
            "support_sha256": gf.digest(expected),
            "distinct_histories": len(histories),
            "distinct_graphs": len(distinct),
            "distinct_infeasible_graphs": sum(not any(support) for support in oracle.values()),
            "distinct_output_tables": len(tables),
            "solvers": counts,
        }
    return {"source": source, "parent_classifier_sha256": parent["table_sha256"],
            "minor_domain": domain, "cohorts": cohorts}
