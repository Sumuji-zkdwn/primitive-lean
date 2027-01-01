"""Compare inherited feature compositions on unseen bipartite graph classes."""
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import permutations, product

from tools.autonomy import forge_recombination as rc, generic_forge as gf

N = gf.DOMAIN_SIZE["grid3"]
PERMUTATIONS = tuple(permutations(range(3)))
LEARNED_PREFIXES = ("new/", "residual/")


def degrees(graph):
    rows = [(graph >> (3*r)) & 7 for r in range(3)]
    columns = [(graph & (0b001001001 << c)).bit_count() for c in range(3)]
    return rows, columns


def labels(graph):
    rows, _ = degrees(graph)
    by_permutation = any(all(rows[r] & (1 << perm[r]) for r in range(3))
                         for perm in PERMUTATIONS)
    by_hall = True
    for subset in range(1, 8):
        neighbors = 0
        for r in range(3):
            if subset & (1 << r):
                neighbors |= rows[r]
        by_hall &= neighbors.bit_count() >= subset.bit_count()
    gf.require(by_permutation == by_hall, "independent matching check")
    return int(by_permutation)


def graph_orbits():
    relabelings = [tuple(3*r+c for r in rows for c in columns)
                   for rows, columns in product(PERMUTATIONS, repeat=2)]
    unseen = set(range(N))
    orbits = []
    while unseen:
        first = min(unseen)
        orbit = sorted({sum(((first >> old) & 1) << new for new, old in enumerate(mapping))
                        for mapping in relabelings})
        orbits.append(orbit)
        unseen.difference_update(orbit)
    return sorted(orbits, key=lambda orbit: sha256(bytes((orbit[0] >> 8, orbit[0] & 255))).digest())


def fit(keys, target, train):
    votes = defaultdict(Counter)
    for x in train:
        votes[keys[x]][target[x]] += 1
    fallback = int(2 * sum(target[x] for x in train) > len(train))
    decisions = {key: int(counts[1] > counts[0]) for key, counts in votes.items()}
    return tuple(decisions.get(key, fallback) for key in keys)


def orbit_features(orbits, table):
    weights = [value.bit_count() for value in table]
    keys = [None] * N
    for orbit in orbits:
        values = [weights[x] for x in orbit]
        limits = min(values), max(values)
        for x in orbit:
            keys[x] = limits
    return keys


def encoded(table):
    return format(sum(y << x for x, y in enumerate(table)), "0128x")


def experiment(lib, rules):
    """Fit one invariant feature at a time; use development only for selection."""
    target = tuple(labels(x) for x in range(N))
    orbits = graph_orbits()
    representatives = [orbit[0] for orbit in orbits]
    cuts = (0, len(orbits)//2, 3*len(orbits)//4, len(orbits))
    train, dev, test = [representatives[a:b] for a, b in zip(cuts, cuts[1:])]
    gf.require(all(target[x] == target[orbit[0]] for orbit in orbits for x in orbit),
               "matching labels must be invariant")

    def exact(table, split):
        return sum(table[x] == target[x] for x in split)

    grid, grammar = lib["grid3"], rules["grid3"]
    identity = grid["identity"]
    references = {
        "majority": fit([0]*N, target, train),
        "exact_lookup": fit(list(range(N)), target, train),
        "edge_count": fit([x.bit_count() for x in range(N)], target, train),
        "degree_profile": fit(
            [(tuple(sorted(r.bit_count() for r in rows)), tuple(sorted(columns)))
             for rows, columns in map(degrees, range(N))], target, train),
        "no_isolated_vertex": tuple(int(all(rows) and all(columns))
                                    for rows, columns in map(degrees, range(N))),
        "exact_matching": target,
    }

    # Keep construction provenance even when two constructions are equivalent:
    # after removing a parent, an alternative derivation of the same map can survive.
    constructions = [(name, None, cols) for name, cols in sorted(grid.items())]
    constructions += [
        (name, rule_id, rc.apply(rule, cols, identity, (1 << N)-1))
        for name, cols in sorted(grid.items()) if name.startswith(LEARNED_PREFIXES)
        for rule, rule_id in sorted(grammar.items())]
    fitted = []
    for name, rule_id, cols in constructions:
        table = fit(orbit_features(orbits, rc.unpack(cols, N)), target, train)
        fitted.append((name, rule_id, table, exact(table, dev)))

    def best(without_parent=None, without_rule=None, roots_only=False):
        distinct = {}
        for name, rule_id, table, dev_score in fitted:
            if name == without_parent or (without_rule is not None and rule_id == without_rule):
                continue
            if roots_only and (name.startswith(LEARNED_PREFIXES) or rule_id is not None):
                continue
            distinct.setdefault(table, (name, rule_id, dev_score, table))
        picked = max(distinct.values(), key=lambda row: row[2])
        return picked, len(distinct)

    def summary(row):
        name, rule_id, dev_score, table = row
        return {"parent": name, "learned_rule": rule_id, "dev": dev_score,
                "test": exact(table, test), "table_sha256": gf.digest(table)}

    winner, distinct = best()
    parent, rule_id, _, prediction = winner
    roots, roots_distinct = best(roots_only=True)
    interventions = [("parent", {"without_parent": parent})]
    if rule_id is not None:
        interventions += [("rule", {"without_rule": rule_id}),
                          ("parent_and_rule", {"without_parent": parent, "without_rule": rule_id})]
    without = {}
    for role, exclusion in interventions:
        alternative, alternative_distinct = best(**exclusion)
        without[role] = {**summary(alternative), "distinct_tables": alternative_distinct,
                         "changed_outputs": sum(x != y for x, y in zip(prediction, alternative[3]))}

    full_prediction = rc.columns(prediction, rc.WIDTH["grid3"])
    legacy, _ = rc.legacy("grid3")
    return {
        "source": {
            "family": "perfect matching in 3-by-3 bipartite graphs",
            "reference": "https://math.mit.edu/~goemans/18433S15/matching-notes.pdf",
            "graph_encoding": "bit 3*r+c denotes edge (r,c)",
            "split": "least integer per row/column relabeling class, SHA-256 of two "
                     "big-endian bytes, first half train, next quarter dev, remainder test",
            "split_sha256": gf.digest([train, dev, test]),
            "class_counts": [len(train), len(dev), len(test)],
            "positive_class_counts": [sum(target[x] for x in split) for split in (train, dev, test)],
            "matrices": N,
            "independent_exact_check": "six permutations agree with seven Hall subset checks",
        },
        "feature": "minimum and maximum output popcount across graph relabelings",
        "constructions": len(constructions),
        "distinct_tables": distinct,
        "roots_only": {**summary(roots), "distinct_tables": roots_distinct},
        "winner": {**summary(winner), "output_bits_hex": encoded(prediction),
                   "matches_inherited_table": full_prediction in grid.values(),
                   "matches_legacy_table": full_prediction in legacy},
        "without": without,
        "references": {k: {"dev": exact(table, dev), "test": exact(table, test),
                           "full_domain": exact(table, range(N)),
                           "same_full_table_as_winner": table == prediction}
                       for k, table in references.items()},
        "resources": {"candidate_table_bytes": N//8, "exact_baseline_table_bytes": 0,
                      "exact_baseline_permutations_per_input_at_most": 6},
    }
