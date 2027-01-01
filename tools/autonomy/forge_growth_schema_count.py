"""Carry exact assignment factors through branches of schema observations."""

from collections import Counter
from hashlib import sha256
from math import prod

from tools.autonomy import forge_growth_assignment_count as count
from tools.autonomy import forge_growth_branch_support as branch
from tools.autonomy import forge_growth_matching_repair as repair
from tools.autonomy import generic_forge as gf

REFERENCE = "https://adventofcode.com/2020/day/16"
SIZES = (8, 12)
FAMILIES = ("separate", "overlapping")
SCENARIOS = 8
POLICIES = ("direct", "raw_factors", "retained_support", "retained_factors")


def factor_step(rows, previous, stats, *, allow_spare=False, solve=count.subset_count):
    """Count this graph using only identical components in the parent's factors."""
    components = count.balanced_components(rows, allow_spare=allow_spare)
    if components is None:
        return 0, {}

    factors = {}
    for component in components:
        # Row order cannot affect the count. Keep the original column labels.
        key = tuple(sorted(component))
        if key in previous:
            factors[key] = previous[key]
            stats["factor_hits"] += 1
        else:
            factors[key] = solve(component, stats)
            stats["factor_calls"] += 1
    return prod(factors.values()), factors


def evaluate(trees, size, policy):
    full = (1 << size) - 1
    stats = Counter()
    outputs = []

    def visit(node, previous_state, previous_factors, live_masks):
        rows, children = node
        state = None
        if policy == "retained_factors":
            state = repair.advance(rows, full, stats, previous_state)
            rows = state[1]
        total, factors = factor_step(rows, previous_factors, stats)
        outputs.append(total)
        live_masks += sum(map(len, factors))
        stats["peak_factor_row_masks"] = max(stats["peak_factor_row_masks"], live_masks)
        for child in children:
            visit(child, state, factors, live_masks)

    if policy in ("direct", "retained_support"):
        return count.evaluate(trees, size, policy)
    for tree in trees:
        visit(tree, None, {}, 0)
    return outputs, dict(stats, exact_snapshots=len(outputs))


def schema_case(size, family, scenario):
    """Generate field rules and observation batches without reading solver outputs."""
    prefix = f"forge-schema-count/v1/{size}/{family}/{scenario}"

    def rank(*parts):
        return int.from_bytes(sha256(repr((prefix, *parts)).encode()).digest())

    group_size = size // 2
    bases = [40 * (field // group_size) for field in range(size)]
    rules = []
    for field, base in enumerate(bases):
        first = rank("low", field) % 5 + 1 if field else 0
        second = rank("high", field) % 6
        rules.append(((base + first, base + first + 10), (200 + second, 210 + second)))

    layout = sorted(range(size), key=lambda field: rank("column", field))
    separate = family == "separate"
    anchor = tuple(bases[field] + 6 if separate else 206 for field in layout)
    changed_columns = 1 if separate else 3
    interval = 0 if separate else 1

    def build(path, record):
        if len(path) == 3:
            return record, ()
        children = []
        for choice in range(2):
            child = path + (choice,)
            columns = sorted(range(size), key=lambda col: rank("position", child, col))
            updated = list(anchor)
            for col in columns[:changed_columns]:
                field = layout[col]
                start, _ = rules[field][interval]
                updated[col] = start + rank("value", child, col) % 10
            children.append(build(child, tuple(updated)))
        return record, tuple(children)

    record, children = build((), anchor)
    # Every value is valid for some field, but two columns now require field 0.
    conflicting = list(anchor)
    conflict_columns = [col for col, field in enumerate(layout) if field < group_size][:2]
    for col in conflict_columns:
        conflicting[col] = 0
    return tuple(rules), (record, (*children, (tuple(conflicting), ())))


def schema_tree(rules, observations):
    """Intersect the compatibility of each column with successive observations."""
    def visit(node, parent):
        record, children = node
        rows = tuple(prior & sum(1 << field for field, intervals in enumerate(rules)
                                 if any(low <= value < high for low, high in intervals))
                     for prior, value in zip(parent, record, strict=True))
        return rows, tuple(visit(child, rows) for child in children)

    return visit(observations, ((1 << len(rules)) - 1,) * len(rules))


def cohorts():
    for family in FAMILIES:
        for size in SIZES:
            cases = tuple(schema_case(size, family, scenario) for scenario in range(SCENARIOS))
            yield f"{family}/{size}", size, cases, tuple(schema_tree(*case) for case in cases)


def experiment():
    report = {}
    for name, size, cases, trees in cohorts():
        graphs = [rows for tree in trees for rows in branch.snapshots(tree)]
        exact = {rows: count.ryser_count(rows) for rows in dict.fromkeys(graphs)}
        expected = [exact[rows] for rows in graphs]
        solvers = {}
        tables = set()
        for policy in POLICIES:
            actual, solvers[policy] = evaluate(trees, size, policy)
            gf.require(actual == expected, f"schema count disagrees with Ryser: {policy}")
            tables.add(tuple(actual))
        report[name] = {
            "observations_sha256": gf.digest(cases), "trees_sha256": gf.digest(trees),
            "counts_sha256": gf.digest(expected), "distinct_graphs": len(exact),
            "distinct_infeasible_graphs": sum(total == 0 for total in exact.values()),
            "distinct_output_tables": len(tables), "solvers": solvers,
        }
    return {"source": {"reference": REFERENCE, "sizes": list(SIZES), "families": list(FAMILIES),
                       "scenarios_per_family_and_size": SCENARIOS, "binary_depth": 3,
                       "root_conflict_children": 1},
            "cohorts": report}
