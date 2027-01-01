"""Count perfect assignments after reusing exact support on deletion branches."""

from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import chain
from math import prod

from tools.autonomy import forge_growth_branch_support as branch
from tools.autonomy import forge_growth_incremental_support as incremental
from tools.autonomy import generic_forge as gf

REFERENCE = "https://atcoder.jp/contests/dp/tasks/dp_o?lang=en"
SIZES = (10, 12)
FAMILIES = ("blocks", "one_way", "unstructured")
SCENARIOS = 8
POLICIES = ("direct", "raw_components", "cold_support", "retained_support")


def subset_count(rows, stats):
    """Count row-saturating injections by used columns, in minimum-degree row order."""
    ordered = sorted(rows, key=int.bit_count)

    @cache
    def visit(used):
        stats["subset_states"] += 1
        depth = used.bit_count()
        if depth == len(ordered):
            return 1
        options = ordered[depth] & ~used
        total = 0
        while options:
            edge = options & -options
            total += visit(used | edge)
            options ^= edge
        return total

    # Discard the exponential cache before moving to another component.
    total = visit(0)
    stats["peak_subset_states"] = max(stats["peak_subset_states"], visit.cache_info().currsize)
    visit.cache_clear()
    return total


def component_count(rows, stats):
    """Multiply counts on disjoint row-column components of a square graph."""
    components = balanced_components(rows)
    if components is None:
        return 0
    stats["components"] += len(components)
    return prod(subset_count(component, stats) for component in components)


def balanced_components(rows, *, allow_spare=False):
    """Group connected row masks; reject shortages, or imbalance in square mode."""
    if any(row == 0 for row in rows):
        return None
    pending = list(rows)
    components = []
    while pending:
        component = [pending.pop()]
        columns = component[0]
        for _ in range(len(pending)):
            linked, pending = partition_rows(pending, columns)
            if not linked:
                break
            component.extend(linked)
            for row in linked:
                columns |= row
        capacity = columns.bit_count()
        if capacity < len(component) or (not allow_spare and capacity != len(component)):
            return None
        components.append(component)
    return components


def partition_rows(rows, columns):
    linked, other = [], []
    for row in rows:
        (linked if row & columns else other).append(row)
    return linked, other


def ryser_count(rows):
    """Independent exact inclusion-exclusion reference using Gray-order column sets."""
    size = len(rows)
    column_rows = [[i for i, row in enumerate(rows) if row & (1 << col)]
                   for col in range(size)]
    degrees = [0] * size
    total = int(size == 0)
    gray = 0
    for index in range(1, 1 << size):
        edge = index & -index
        gray ^= edge
        delta = 1 if gray & edge else -1
        for row in column_rows[edge.bit_length() - 1]:
            degrees[row] += delta
        term = prod(degrees)
        total += term if (size + index) % 2 == 0 else -term
    return total


def deletion_tree(size, family, scenario):
    """Construct synthetic inputs before evaluating any method."""
    prefix = f"forge-assignment-count/v1/{size}/{family}/{scenario}"

    def key(*parts):
        return sha256("/".join((prefix, *map(str, parts))).encode()).digest()

    def allowed(row, col):
        if family == "unstructured":
            return key("edge", row, col)[0] < 160
        # Interleave the two groups; edges across them go in one direction.
        if row % 2 == col % 2:
            return row == col or key("edge", row, col)[0] < 192
        return family == "one_way" and row % 2 == 0

    rows = tuple(sum(1 << col for col in range(size) if allowed(row, col))
                 for row in range(size))

    def build(domains, path):
        if len(path) == 2:
            return domains, ()
        edges = [(row, col) for row, mask in enumerate(domains)
                 for col in range(size) if mask & (1 << col)]
        children = []
        for row, col in sorted(edges, key=lambda edge: key("delete", path, *edge))[:2]:
            updated = domains[:row] + (domains[row] ^ (1 << col),) + domains[row + 1:]
            children.append(build(updated, path + ((row, col),)))
        return domains, tuple(children)

    return build(rows, ())


def evaluate(trees, size, policy):
    stats = Counter()
    full = (1 << size) - 1
    outputs = []
    for tree in trees:
        graphs = branch.snapshots(tree)
        if policy == "retained_support":
            graphs = branch.evaluate(tree, full, stats)
        elif policy == "cold_support":
            graphs = branch.evaluate_baseline(tree, full, stats, incremental.alternating_support)
        count = subset_count if policy == "direct" else component_count
        outputs.extend(count(rows, stats) for rows in graphs)
    return outputs, dict(stats, exact_snapshots=len(outputs))


def experiment():
    cohorts = {}
    for family in FAMILIES:
        for size in SIZES:
            trees = tuple(deletion_tree(size, family, scenario) for scenario in range(SCENARIOS))
            graphs = tuple(chain.from_iterable(map(branch.snapshots, trees)))
            exact = {rows: ryser_count(rows) for rows in dict.fromkeys(graphs)}
            expected = [exact[rows] for rows in graphs]
            counts = {}
            tables = set()
            for policy in POLICIES:
                actual, counts[policy] = evaluate(trees, size, policy)
                gf.require(actual == expected, f"assignment count disagrees with Ryser: {policy}")
                tables.add(tuple(actual))
            cohorts[f"{family}/{size}"] = {
                "trees_sha256": gf.digest(trees), "counts_sha256": gf.digest(expected),
                "distinct_graphs": len(exact), "distinct_output_tables": len(tables),
                "distinct_infeasible_graphs": sum(count == 0 for count in exact.values()),
                "solvers": counts,
            }
    return {"source": {"reference": REFERENCE, "sizes": list(SIZES), "families": list(FAMILIES),
                       "scenarios_per_family_and_size": SCENARIOS, "branching": [2, 2]},
            "cohorts": cohorts}
