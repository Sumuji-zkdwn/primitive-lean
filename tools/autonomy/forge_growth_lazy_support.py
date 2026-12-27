"""Schedule inherited features only where they can resolve exact fallback."""
from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256

from tools.autonomy import forge_growth_certified_support as certified
from tools.autonomy import forge_growth_matching as matching, generic_forge as gf

FULL = (1 << 9) - 1
ROWS = tuple(tuple(9 * row + col for col in range(9)) for row in range(9))
COLS = tuple(zip(*ROWS))
BOXES = tuple(tuple(9 * (r + dr) + c + dc for dr in range(3) for dc in range(3))
             for r in range(0, 9, 3) for c in range(0, 9, 3))
UNITS = ROWS + COLS + BOXES
CELL_UNITS = tuple(tuple(unit for unit in UNITS if i in unit) for i in range(81))
CLUES = (24, 32, 40, 48)


def compile_dispatch(base, refined):
    """Skip keys already resolved or for which no parent output resolves them."""
    deferred = defaultdict(dict)
    for key, label in refined.items():
        base_key, bit = key[:-1], key[-1]
        if base_key not in base:
            deferred[base_key][bit] = label
    return dict(deferred)


def sudoku_board(seed, clues):
    """Generate a completion independently by backtracking, then mask cells."""
    board = [0] * 81
    digits = tuple(certified.edges(FULL))
    orders = [sorted(digits, key=lambda bit: sha256(f"forge-sudoku/v1/{seed}/{i}/{bit}".encode()).digest())
              for i in range(81)]

    def fill(i):
        if i == 81:
            return True
        used = used_digits(board, CELL_UNITS[i])
        for bit in orders[i]:
            if not used & bit:
                board[i] = bit
                if fill(i + 1):
                    return True
        board[i] = 0
        return False

    gf.require(fill(0), "failed to generate a Sudoku completion")
    cells = sorted(range(81), key=lambda i: sha256(f"forge-sudoku/mask/v1/{seed}/{i}".encode()).digest())
    keep = set(cells[:clues])
    return tuple(value if i in keep else 0 for i, value in enumerate(board))


def used_digits(board, units):
    used = 0
    for unit in units:
        for i in unit:
            used |= board[i]
    return used


def unit_cases(board):
    allowed = tuple(FULL ^ used_digits(board, units) for units in CELL_UNITS)
    for unit in UNITS:
        missing = FULL ^ used_digits(board, (unit,))
        yield tuple(allowed[i] for i in unit if not board[i]), missing


def oracle(rows, missing):
    """Build the union of complete assignments using suffix feasibility states."""
    @cache
    def feasible(row, available):
        return row == len(rows) or any(feasible(row + 1, available ^ bit)
                                      for bit in certified.edges(rows[row] & available))

    reachable = {missing}
    support = []
    for row, choices in enumerate(rows):
        kept = 0
        next_states = set()
        for available in reachable:
            for bit in certified.edges(choices & available):
                if feasible(row + 1, available ^ bit):
                    kept |= bit
                    next_states.add(available ^ bit)
        support.append(kept)
        reachable = next_states
    return tuple(support), feasible.cache_info().misses


def cofactor_support(rows, missing, match3):
    """Keep a candidate exactly when forcing it leaves a matchable cofactor."""
    def match(rest, available):
        if not rest:
            return True
        if len(rest) == 3:
            columns = tuple(certified.edges(available))
            graph = sum(1 << (3 * r + c) for r, row in enumerate(rest)
                        for c, bit in enumerate(columns) if row & bit)
            return match3(graph)
        row = min(range(len(rest)), key=lambda i: (rest[i] & available).bit_count())
        return any(match(rest[:row] + rest[row + 1:], available ^ bit)
                   for bit in certified.edges(rest[row] & available))

    return tuple(sum(bit for bit in certified.edges(choices)
                     if match(rows[:row] + rows[row + 1:], missing ^ bit))
                 for row, choices in enumerate(rows))


def prepare_dispatch(parent):
    prior = int(parent["output_bits_hex"], 16)
    gf.require(0 <= prior < (1 << matching.N)
               and gf.digest(tuple((prior >> x) & 1 for x in range(matching.N)))
               == parent["table_sha256"],
               "inherited classifier identity")
    labels = tuple(matching.labels(x) for x in range(matching.N))
    packed = int(matching.encoded(labels), 16)
    base = certified.compile_guard(labels)
    refined = certified.compile_guard(labels, prior)
    deferred = compile_dispatch(base, refined)

    def decision(graph, solver, stats):
        stats["minor_calls"] += 1
        if solver == "packed":
            return (packed >> graph) & 1
        key = certified.features(graph)
        if solver == "eager" or (solver == "lazy" and key in deferred):
            stats["parent_reads"] += 1
            bit = (prior >> graph) & 1
            label = (refined.get(key + (bit,)) if solver == "eager" else deferred[key].get(bit))
        else:
            label = base.get(key)
        if label is not None:
            return label
        stats["fallbacks"] += 1
        for pattern in certified.PATTERNS_3:
            stats["permutation_checks"] += 1
            if graph & pattern == pattern:
                return 1
        return 0

    solvers = ("eager", "lazy", "parent_removed", "packed")
    routes = {}
    distinct_partial = set()
    for solver in solvers:
        stats = Counter(minor_calls=0, parent_reads=0, fallbacks=0, permutation_checks=0)
        flags = []
        for graph, expected in enumerate(labels):
            before = stats["fallbacks"]
            gf.require(decision(graph, solver, stats) == expected, "exact minor dispatch")
            flags.append(None if stats["fallbacks"] != before else expected)
        routes[solver] = dict(stats, partial_sha256=gf.digest(flags))
        distinct_partial.add(tuple(flags))
    gf.require(routes["eager"]["partial_sha256"] == routes["lazy"]["partial_sha256"],
               "lazy dispatch changed the full-domain fallback behavior")

    domain = {"inputs": matching.N, "distinct_partial_tables": len(distinct_partial),
              "distinct_completed_tables": 1, "routes": routes,
              "base_keys": len(base), "deferred_keys": len(deferred),
              "deferred_entries": sum(map(len, deferred.values()))}
    return decision, domain


def experiment(parent, evidence):
    decision, domain = prepare_dispatch(parent)
    gf.require(parent["table_sha256"] == evidence["parent_classifier_sha256"],
               "inherited classifier identity")
    for solver, original in (("eager", "certified_parent"), ("parent_removed", "parent_removed")):
        gf.require(domain["routes"][solver]["partial_sha256"]
                   == evidence["certification"]["partial_table_sha256"][original],
                   "inherited partial certificate identity")
    solvers = tuple(domain["routes"])
    boards = {str(clues): [sudoku_board(seed, clues) for seed in range(16 * group, 16 * (group + 1))]
              for group, clues in enumerate(CLUES)}
    gf.require(len({board for group in boards.values() for board in group}) == 64,
               "Sudoku checkpoint needs distinct boards")
    counts = {}
    for clue_count, group in boards.items():
        cases = [case for board in group for case in unit_cases(board)]
        references = [oracle(*case) for case in cases]
        counts[clue_count] = {
            "units": len(cases),
            "present_edges": sum(x.bit_count() for rows, _ in cases for x in rows),
            "supported_edges": sum(x.bit_count() for row, _ in references for x in row),
            "oracle_states": sum(states for _, states in references),
            "solvers": {},
        }
        for solver in solvers:
            stats = Counter(minor_calls=0, parent_reads=0, fallbacks=0, permutation_checks=0)
            for case, (expected, _) in zip(cases, references):
                result = cofactor_support(*case, lambda graph: decision(graph, solver, stats))
                gf.require(result == expected, "Sudoku unit support disagrees with suffix oracle")
            counts[clue_count]["solvers"][solver] = dict(stats, exact_units=len(cases))

    return {
        "source": {
            "family": "all-different candidate filtering in generated 9x9 Sudoku",
            "reference": "https://projecteuler.net/problem=96",
            "cohort_sha256": gf.digest(boards),
            "boards_per_clue_count": 16,
            "units_per_board": len(UNITS),
        },
        "parent_classifier_sha256": parent["table_sha256"],
        "minor_domain": domain,
        "counts": counts,
        "resources": {"parent_payload_bytes": matching.N // 8,
                      "exact_lookup_payload_bytes": matching.N // 8,
                      "oracle_fitted_payload_bytes": 0},
    }
