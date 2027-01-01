"""Count labeled assignments by grouping candidates over the remaining rows."""

from collections import Counter
from hashlib import sha256
from itertools import chain

from tools.autonomy import forge_growth_branch_support as branch
from tools.autonomy import forge_growth_grouped_count as grouped
from tools.autonomy import forge_growth_injection_count as injection
from tools.autonomy import generic_forge as gf

SIZES = ((6, 12), (8, 12))
FAMILIES = ("separate", "shared", "late_merge")


def suffix_count(rows, stats):
    """Track multiplicities of unused columns that agree on all remaining rows."""
    ordered = sorted(rows, key=int.bit_count)
    capacities = Counter(grouped.column_neighborhoods(ordered).values())
    classes = sorted(capacities)
    frontier = {tuple(capacities[key] for key in classes): 1}
    stats["suffix_calls"] += 1

    for _ in ordered:
        stats["subset_states"] += len(frontier)
        stats["peak_subset_states"] = max(stats["peak_subset_states"], len(frontier))
        next_classes = sorted({key >> 1 for key in classes if key > 1})
        next_index = {key: index for index, key in enumerate(next_classes)}
        projections = [next_index.get(key >> 1) for key in classes]
        eligible = [index for index, key in enumerate(classes) if key & 1]
        stats["suffix_merges"] += sum(key > 1 for key in classes) - len(next_classes)
        next_frontier = Counter()
        for remaining, ways in frontier.items():
            projected = [0] * len(next_classes)
            for available, target in zip(remaining, projections):
                if target is not None:
                    projected[target] += available
            for index in eligible:
                choices = remaining[index]
                if not choices:
                    continue
                target = projections[index]
                if target is not None:
                    projected[target] -= 1
                next_frontier[tuple(projected)] += choices * ways
                if target is not None:
                    projected[target] += 1

        classes, frontier = next_classes, next_frontier
    stats["subset_states"] += len(frontier)
    stats["peak_subset_states"] = max(stats["peak_subset_states"], len(frontier))
    return frontier.get((), 0)


def observation_tree(height, width, family, scenario):
    """Freeze three compatibility distributions and their deletions before counting."""
    prefix = f"forge-suffix-count/v1/{height}/{width}/{family}/{scenario}"

    def rank(*parts):
        return sha256(repr((prefix, *parts)).encode()).digest()

    layout = sorted(range(width), key=lambda col: rank("candidate", col))

    def allowed(row, index):
        if family == "separate":
            if row % 2 != index % 2:
                return False
            return row == index or rank("local", row, index)[0] < 160
        if family == "shared":
            return row == index or rank("cross", row, index)[0] < 140
        if row < 3:
            # Select bit patterns over three scarce rows, with a guaranteed witness.
            return row == index or (index % 8) & (1 << row)
        return rank("tail", row, index % 3)[0] < 215 or row % 3 == index % 3

    rows = tuple(sum(1 << col for index, col in enumerate(layout) if allowed(row, index))
                 for row in range(height))

    def build(domains, path):
        if len(path) == grouped.DEPTH:
            return domains, ()
        removed = min(layout, key=lambda col: rank("absence", path, col))
        without = tuple(mask & ~(1 << removed) for mask in domains)
        selected = min(range(height), key=lambda row: rank("request", path, row))
        allowed_columns = sum(1 << col for col in layout if rank("change", path, col)[0] < 176)
        narrowed = domains[:selected] + (domains[selected] & allowed_columns,) + domains[selected + 1:]
        return domains, (build(without, path + (0,)), build(narrowed, path + (1,)))

    return build(rows, ())


def cohorts():
    for family in FAMILIES:
        for height, width in SIZES:
            trees = tuple(observation_tree(height, width, family, scenario)
                          for scenario in range(grouped.SCENARIOS))
            yield f"{family}/{height}x{width}", width, trees


def experiment():
    report = {}
    policies = (
        ("parent", "retained_factors", grouped.grouped_count),
        ("suffix_without_factors", "support_without_factors", suffix_count),
        ("suffix_with_factors", "retained_factors", suffix_count),
    )
    for label, width, trees in cohorts():
        graphs = tuple(chain.from_iterable(map(branch.snapshots, trees)))
        exact = {rows: injection.column_count(rows, width) for rows in dict.fromkeys(graphs)}
        expected = [exact[rows] for rows in graphs]
        tables = {tuple(expected)}
        solvers = {}
        for method, policy, solve in policies:
            actual, solvers[method] = injection.evaluate(trees, width, policy, solve=solve)
            gf.require(actual == expected, f"suffix injection counts disagree with column DP: {method}")
            tables.add(tuple(actual))
        report[label] = {
            "trees_sha256": gf.digest(trees),
            "counts_sha256": gf.digest(expected),
            "distinct_graphs": len(exact),
            "distinct_infeasible_graphs": sum(total == 0 for total in exact.values()),
            "distinct_output_tables": len(tables),
            "solvers": solvers,
        }
    return {"source": {"sizes": [list(size) for size in SIZES], "families": list(FAMILIES),
                       "scenarios_per_family_and_size": grouped.SCENARIOS,
                       "binary_depth": grouped.DEPTH}, "cohorts": report}
