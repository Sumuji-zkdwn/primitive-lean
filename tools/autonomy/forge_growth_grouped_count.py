"""Count labeled injections with interchangeable compatibility columns."""

from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import chain

from tools.autonomy import forge_growth_assignment_count as assignment
from tools.autonomy import forge_growth_branch_support as branch
from tools.autonomy import forge_growth_injection_count as injection
from tools.autonomy import generic_forge as gf

SIZES = ((6, 12), (8, 12))
FAMILIES = ("repeated", "individual", "shared")
SCENARIOS = 8
DEPTH = 3


def column_neighborhoods(ordered):
    """Map each active labeled column to the rows that can use it."""
    neighborhoods = {}
    for index, row in enumerate(ordered):
        while row:
            column = row & -row
            row ^= column
            neighborhoods[column] = neighborhoods.get(column, 0) | (1 << index)
    return neighborhoods


def grouped_count(rows, stats):
    """Track one used-count per column class, weighting by unused labeled columns."""
    ordered = sorted(rows, key=int.bit_count)
    neighborhoods = column_neighborhoods(ordered)
    capacities = Counter(neighborhoods.values())
    if len(capacities) == len(neighborhoods):
        return assignment.subset_count(rows, stats)

    eligible = [[] for _ in ordered]
    stride = 1
    for neighbors, capacity in sorted(capacities.items()):
        for index, options in enumerate(eligible):
            if neighbors & (1 << index):
                options.append((capacity, stride))
        stride *= capacity + 1

    stats["grouped_calls"] += 1
    stats["merged_columns"] += len(neighborhoods) - len(capacities)

    @cache
    def visit(used, depth):
        stats["subset_states"] += 1
        if depth == len(ordered):
            return 1
        total = 0
        for capacity, stride in eligible[depth]:
            remaining = capacity - (used // stride) % (capacity + 1)
            if remaining:
                total += remaining * visit(used + stride, depth + 1)
        return total

    total = visit(0, 0)
    stats["peak_subset_states"] = max(stats["peak_subset_states"], visit.cache_info().currsize)
    visit.cache_clear()
    return total


def observation_tree(row_count, columns, family, scenario):
    """Generate new deletions in two local pools with independently varied columns."""
    prefix = f"forge-grouped-count/v1/{row_count}/{columns}/{family}/{scenario}"

    def rank(*parts):
        return sha256(repr((prefix, *parts)).encode()).digest()

    layout = sorted(range(columns), key=lambda col: rank("column", col))
    group_width = columns // 2
    group_height = row_count // 2
    class_width = 1 if family == "individual" else 2

    def allowed(row, index):
        same_pool = row // group_height == index // group_width
        if not same_pool and family != "shared":
            return False
        local_slot = index % group_width // class_width
        anchor = same_pool and local_slot == (row % group_height) // class_width
        return anchor or rank("compatible", row, index // class_width)[0] < 180

    rows = tuple(sum(1 << col for index, col in enumerate(layout) if allowed(row, index))
                 for row in range(row_count))

    def build(domains, path):
        if len(path) == DEPTH:
            return domains, ()
        removed = min(layout, key=lambda col: rank("withdraw", path, col))
        without = tuple(mask & ~(1 << removed) for mask in domains)
        selected = min(range(row_count), key=lambda row: rank("row", path, row))
        restriction = sum(1 << col for col in layout if rank("restrict", path, col)[0] < 180)
        narrowed = domains[:selected] + (domains[selected] & restriction,) + domains[selected + 1:]
        return domains, (build(without, path + (0,)), build(narrowed, path + (1,)))

    return build(rows, ())


def cohorts():
    for family in FAMILIES:
        for row_count, columns in SIZES:
            trees = tuple(observation_tree(row_count, columns, family, seed) for seed in range(SCENARIOS))
            yield f"{family}/{row_count}x{columns}", columns, trees


def experiment():
    report = {}
    for name, columns, trees in cohorts():
        graphs = tuple(chain.from_iterable(map(branch.snapshots, trees)))
        exact = {rows: injection.column_count(rows, columns) for rows in dict.fromkeys(graphs)}
        expected = [exact[rows] for rows in graphs]
        results = {}
        tables = set()
        policies = (
            ("parent", "retained_factors", assignment.subset_count),
            ("grouped_without_factors", "support_without_factors", grouped_count),
            ("grouped_with_factors", "retained_factors", grouped_count),
        )
        for label, policy, solve in policies:
            actual, results[label] = injection.evaluate(trees, columns, policy, solve=solve)
            gf.require(actual == expected, f"grouped injection counts disagree with column DP: {label}")
            tables.add(tuple(actual))
        report[name] = {
            "trees_sha256": gf.digest(trees),
            "counts_sha256": gf.digest(expected),
            "distinct_graphs": len(exact),
            "distinct_infeasible_graphs": sum(total == 0 for total in exact.values()),
            "distinct_output_tables": len(tables),
            "solvers": results,
        }
    return {"source": {"sizes": [list(size) for size in SIZES], "families": list(FAMILIES),
                       "scenarios_per_family_and_size": SCENARIOS, "binary_depth": DEPTH},
            "cohorts": report}
