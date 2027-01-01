"""Compile finite certificates for a reused classifier, with exact fallback."""
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import permutations

from tools.autonomy import forge_growth_edge_support as edge_support
from tools.autonomy import forge_growth_matching as matching, generic_forge as gf

DENSITIES = (51, 90, 128, 179)
CASES_PER_DENSITY = 1024
PATTERNS_3 = tuple(sum(1 << (3 * r + c) for r, c in enumerate(order))
                   for order in matching.PERMUTATIONS)
PATTERNS_5 = tuple(sum(1 << (5 * r + c) for r, c in enumerate(order))
                   for order in permutations(range(5)))
MINORS_5 = tuple(tuple(5 * r + c for r in range(5) if r != row
                       for c in range(5) if c != col)
                 for row in range(5) for col in range(5))


def features(graph):
    rows, columns = matching.degrees(graph)
    return graph.bit_count(), bool(all(rows) and all(columns))


def compile_guard(labels, prior=None):
    """Resolve a feature bucket only if every input in it has one exact label."""
    buckets = defaultdict(set)
    for graph, label in enumerate(labels):
        key = features(graph)
        if prior is not None:
            key += ((prior >> graph) & 1,)
        buckets[key].add(label)
    return {key: next(iter(values)) for key, values in buckets.items() if len(values) == 1}


def minor(graph, indices):
    return sum(((graph >> old) & 1) << new for new, old in enumerate(indices))


def edges(graph):
    while graph:
        edge = graph & -graph
        graph ^= edge
        yield edge


def match4(graph, match3):
    rows = tuple((graph >> (4 * r)) & 15 for r in range(4))
    row = min(range(4), key=lambda r: rows[r].bit_count())
    return any(match3(minor(graph, edge_support.MINORS[4 * row + edge.bit_length() - 1]))
               for edge in edges(rows[row]))


def sample_graphs():
    seen = set()
    groups = {}
    for cutoff in DENSITIES:
        group = []
        index = 0
        while len(group) < CASES_PER_DENSITY:
            data = sha256(f"forge-assignment-5x5/v1/{cutoff}/{index}".encode()).digest()
            graph = sum((value < cutoff) << bit for bit, value in enumerate(data[:25]))
            if graph not in seen:
                seen.add(graph)
                group.append(graph)
            index += 1
        groups[str(cutoff)] = group
    return groups


def experiment(parent):
    prior = int(parent["output_bits_hex"], 16)
    gf.require(0 <= prior < (1 << matching.N)
               and gf.digest(tuple((prior >> x) & 1 for x in range(matching.N)))
               == parent["table_sha256"], "matching classifier table")
    labels = tuple(matching.labels(x) for x in range(matching.N))
    packed = int(matching.encoded(labels), 16)
    inherited = compile_guard(labels, prior)
    removed = compile_guard(labels)
    partial = {
        "certified_parent": tuple(inherited.get(features(x) + ((prior >> x) & 1,))
                                  for x in range(matching.N)),
        "parent_removed": tuple(removed.get(features(x)) for x in range(matching.N)),
    }
    gf.require(all(value is None or value == labels[x]
                   for table in partial.values() for x, value in enumerate(table)),
               "a certified bucket has an incorrect label")

    groups = sample_graphs()
    counts = {}
    for cutoff, graphs in groups.items():
        reference = []
        for graph in graphs:
            support = 0
            for pattern in PATTERNS_5:
                if graph & pattern == pattern:
                    support |= pattern
            reference.append(support)
        counts[cutoff] = {"present_edges": sum(x.bit_count() for x in graphs),
                          "graphs_with_matching": sum(map(bool, reference)), "solvers": {}}
        for name in (*partial, "exact_cofactor", "packed_cofactor"):
            stats = Counter(match3_calls=0, fallbacks=0, pattern_checks=0)

            def match3(graph):
                stats["match3_calls"] += 1
                if name == "packed_cofactor":
                    return (packed >> graph) & 1
                if name in partial:
                    key = features(graph)
                    value = (inherited.get(key + ((prior >> graph) & 1,))
                             if name == "certified_parent" else removed.get(key))
                    if value is not None:
                        return value
                stats["fallbacks"] += 1
                for pattern in PATTERNS_3:
                    stats["pattern_checks"] += 1
                    if graph & pattern == pattern:
                        return True
                return False

            for graph, expected in zip(graphs, reference):
                actual = sum(edge for edge in edges(graph)
                             if match4(minor(graph, MINORS_5[edge.bit_length() - 1]), match3))
                gf.require(actual == expected, f"incorrect support mask: {name} on {graph}")
            counts[cutoff]["solvers"][name] = dict(stats, exact_masks=len(graphs))
    return {
        "source": {
            "family": "edge support in balanced 5-by-5 assignment",
            "reference": "https://cdn.aaai.org/AAAI/1994/AAAI94-055.pdf",
            "sample": "unique across groups; first 25 SHA-256 bytes below cutoff select present edges",
            "graphs_per_cutoff": CASES_PER_DENSITY,
            "cohort_sha256": gf.digest(groups),
        },
        "parent_classifier_sha256": parent["table_sha256"],
        "certification": {
            "inputs": matching.N,
            "distinct_partial_tables": len(set(partial.values())),
            "changed_routes": sum(x != y for x, y in zip(*partial.values())),
            "certified_inputs": {name: sum(x is not None for x in row)
                                 for name, row in partial.items()},
            "partial_table_sha256": {name: gf.digest(row) for name, row in partial.items()},
            "guard_entries": {"certified_parent": len(inherited), "parent_removed": len(removed)},
        },
        "counts": counts,
        "resources": {"parent_payload_bytes": matching.N // 8,
                      "exact_lookup_payload_bytes": matching.N // 8,
                      "union_permutation_checks_per_graph": len(PATTERNS_5)},
    }
