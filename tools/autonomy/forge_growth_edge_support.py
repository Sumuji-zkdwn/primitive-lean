"""Lift a replayed 3×3 classifier to 4×4 all-different edge filtering."""
from itertools import permutations

from tools.autonomy import forge_growth_matching as matching, generic_forge as gf

SIZE = 4
CELLS = range(SIZE * SIZE)
PATTERNS = tuple(sum(1 << (SIZE * row + col) for row, col in enumerate(order))
                 for order in permutations(range(SIZE)))
MINORS = tuple(tuple(SIZE * r + c for r in range(SIZE) if r != row
                     for c in range(SIZE) if c != col)
               for row in range(SIZE) for col in range(SIZE))


def experiment(parent):
    """Compare each filter on every graph, including graphs with no assignment."""
    packed = int(parent["output_bits_hex"], 16)
    prior = tuple((packed >> graph) & 1 for graph in range(matching.N))
    gf.require(0 <= packed < 1 << matching.N and gf.digest(prior) == parent["table_sha256"],
               "matching classifier table")
    isolated_check = tuple(int(all(rows) and all(columns))
                           for rows, columns in map(matching.degrees, range(matching.N)))
    exact_minor = tuple(matching.labels(graph) for graph in range(matching.N))
    tables = {name: [] for name in ("inherited", "parent_removed", "no_isolated_minor", "exact")}
    nonempty_support = 0
    edge_count = 0
    for graph in range(1 << len(CELLS)):
        support = 0
        for pattern in PATTERNS:
            if graph & pattern == pattern:
                support |= pattern

        predicted = by_degree = by_cofactor = 0
        edges = graph
        while edges:
            edge = edges & -edges
            edges ^= edge
            minor = sum(((graph >> old) & 1) << new
                        for new, old in enumerate(MINORS[edge.bit_length() - 1]))
            predicted |= edge * prior[minor]
            by_degree |= edge * isolated_check[minor]
            by_cofactor |= edge * exact_minor[minor]

        gf.require(support == by_cofactor, "edge deletion and direct matching disagree")
        nonempty_support += bool(support)
        edge_count += graph.bit_count()
        tables["inherited"].append(predicted)
        tables["parent_removed"].append(graph)
        tables["no_isolated_minor"].append(by_degree)
        tables["exact"].append(support)

    reference = tables["exact"]
    withheld = tables["inherited"]
    scores = {}
    distinct = {}
    for name, outputs in tables.items():
        table = tuple(outputs)
        if table in distinct:
            scores[name] = distinct[table]
            continue
        pairs = list(zip(table, reference))
        scores[name] = {
            "exact_masks": sum(actual == expected for actual, expected in pairs),
            "lost_supported_edges": sum((expected & ~actual).bit_count() for actual, expected in pairs),
            "kept_unsupported_edges": sum((actual & ~expected).bit_count() for actual, expected in pairs),
            "graphs_changed_from_inherited": sum(a != b for a, b in zip(table, withheld)),
            "table_sha256": gf.digest(table),
        }
        distinct[table] = scores[name]
    return {
        "source": {
            "family": "support of every edge in balanced 4-by-4 all-different constraints",
            "reference": "https://cdn.aaai.org/AAAI/1994/AAAI94-055.pdf",
            "graph_encoding": "bit 4*r+c denotes row r can take value c",
            "graphs": len(reference), "present_edges": edge_count,
            "graphs_with_matching": nonempty_support,
            "verification": "union of 24 permutation masks equals exact 3-by-3 cofactor filtering",
        },
        "parent_classifier_sha256": parent["table_sha256"],
        "distinct_tables": len(distinct),
        "filters": scores,
        "resources": {
            "inherited_classifier_bytes": matching.N // 8,
            "cofactor_calls_per_graph_at_most": len(CELLS),
            "direct_permutations_per_graph": len(PATTERNS),
            "direct_learned_bytes": 0,
        },
    }
