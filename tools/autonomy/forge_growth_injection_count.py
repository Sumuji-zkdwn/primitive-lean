"""Reuse exact support and component factors to count rectangular assignments."""

from collections import Counter
from hashlib import sha256
from itertools import chain

from tools.autonomy import forge_growth_assignment_count as count
from tools.autonomy import forge_growth_branch_support as branch
from tools.autonomy import forge_growth_matching_repair as repair
from tools.autonomy import forge_growth_schema_count as schema
from tools.autonomy import generic_forge as gf

REFERENCES = (
    "https://adventofcode.com/2020/day/21",
    "https://developers.google.com/optimization/assignment/linear_assignment",
)
SIZES = ((6, 9), (8, 12))
FAMILIES = ("separate", "shared")
SCENARIOS = 8
DEPTH = 3
POLICIES = ("direct", "raw_factors", "support_without_factors", "retained_factors")


def column_count(rows, columns):
    """Independent DP: skip each column or assign it to one still-uncovered row."""
    states = [1] + [0] * ((1 << len(rows)) - 1)
    for col in range(columns):
        options = [1 << i for i, row in enumerate(rows) if row & (1 << col)]
        # Descending order prevents a new state from using this column again.
        for used in range(len(states) - 1, -1, -1):
            ways = states[used]
            if ways:
                for bit in options:
                    if not used & bit:
                        states[used | bit] += ways
    return states[-1]


def evaluate(trees, columns, policy, *, solve=count.subset_count):
    full = (1 << columns) - 1
    stats = Counter()
    outputs = []

    def visit(node, checkpoint, parent_factors, active_keys):
        rows, children = node
        if policy in ("support_without_factors", "retained_factors"):
            checkpoint = repair.advance(rows, full, stats, checkpoint)
            rows = checkpoint[1]
        if policy == "direct":
            total, factors = count.subset_count(rows, stats), {}
        else:
            total, factors = schema.factor_step(
                rows, parent_factors, stats, allow_spare=True, solve=solve)
        outputs.append(total)
        active_keys += sum(map(len, factors))
        stats["peak_factor_row_masks"] = max(stats["peak_factor_row_masks"], active_keys)
        inherited = {} if policy == "support_without_factors" else factors
        for child in children:
            visit(child, checkpoint, inherited, active_keys)

    for tree in trees:
        visit(tree, None, {}, 0)
    return outputs, dict(stats, exact_snapshots=len(outputs))


def observation_tree(rows_count, columns, family, scenario):
    """Freeze compatibility and observation branches before running any solver."""
    prefix = f"forge-injection-count/v1/{rows_count}/{columns}/{family}/{scenario}"

    def rank(*parts):
        return sha256(repr((prefix, *parts)).encode()).digest()

    layout = sorted(range(columns), key=lambda col: rank("column", col))
    # Each independent group starts with at least one spare column.
    boundary = (rows_count + 1) // 2 + 1
    groups = (layout[:boundary], layout[boundary:])
    rows = []
    for row in range(rows_count):
        group = row // (rows_count // 2)
        local = groups[group]
        # Start with a feasible witness and vary the additional compatible edges.
        support = {local[row % (rows_count // 2)]}
        pool = layout if family == "shared" else local
        support.update(col for col in pool if rank("initial", row, col)[0] < 160)
        rows.append(sum(1 << col for col in support))

    def build(domains, path):
        if len(path) == DEPTH:
            return domains, ()
        absent = min(layout, key=lambda col: rank("absent", path, col))
        without = tuple(mask & ~(1 << absent) for mask in domains)
        row = min(range(rows_count), key=lambda i: rank("row", path, i))
        restricted = sum(1 << col for col in layout if rank("compatible", path, col)[0] < 128)
        narrower = domains[:row] + (domains[row] & restricted,) + domains[row + 1:]
        return domains, (build(without, path + (0,)), build(narrower, path + (1,)))

    return build(tuple(rows), ())


def cohorts():
    for family in FAMILIES:
        for rows, columns in SIZES:
            trees = tuple(observation_tree(rows, columns, family, seed) for seed in range(SCENARIOS))
            yield f"{family}/{rows}x{columns}", columns, trees


def experiment():
    report = {}
    for name, columns, trees in cohorts():
        graphs = tuple(chain.from_iterable(map(branch.snapshots, trees)))
        exact = {rows: column_count(rows, columns) for rows in dict.fromkeys(graphs)}
        expected = [exact[rows] for rows in graphs]
        solvers = {}
        tables = set()
        for policy in POLICIES:
            actual, solvers[policy] = evaluate(trees, columns, policy)
            gf.require(actual == expected, f"injection counts disagree with column DP: {policy}")
            tables.add(tuple(actual))
        report[name] = {
            "trees_sha256": gf.digest(trees),
            "counts_sha256": gf.digest(expected),
            "distinct_graphs": len(exact),
            "distinct_infeasible_graphs": sum(total == 0 for total in exact.values()),
            "distinct_output_tables": len(tables),
            "solvers": solvers,
        }
    return {"source": {"references": list(REFERENCES), "sizes": [list(size) for size in SIZES],
                       "families": list(FAMILIES), "scenarios_per_family_and_size": SCENARIOS,
                       "binary_depth": DEPTH}, "cohorts": report}
