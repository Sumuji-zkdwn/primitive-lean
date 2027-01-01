"""Share exact cofactor feasibility states without changing edge support."""
from collections import Counter
from functools import cache
from hashlib import sha256

from tools.autonomy import forge_growth_lazy_support as lazy
from tools.autonomy import generic_forge as gf
from tools.autonomy.forge_growth_certified_support import edges

URL = "https://projecteuler.net/resources/documents/0096_sudoku.txt"
FILE = "0096_sudoku.txt"
DIGEST = "86a5f925807f8a0b9f96bb2924c779b2ce23df4ab0b5a93da78ba94c146b4ecb"


def read_boards(path):
    with path.open("rb") as source:
        data = source.read(5_000)
    gf.require(sha256(data).hexdigest() == DIGEST, "Sudoku snapshot mismatch")
    lines = data.decode("ascii").splitlines()
    boards = []
    for start in range(0, len(lines), 10):
        header, *rows = lines[start:start + 10]
        gf.require(header == f"Grid {len(boards) + 1:02}" and len(rows) == 9
                   and all(len(row) == 9 and row.isdigit() for row in rows),
                   "invalid Sudoku snapshot format")
        board = tuple(0 if ch == "0" else 1 << (int(ch) - 1) for row in rows for ch in row)
        for unit in lazy.UNITS:
            given = [board[i] for i in unit if board[i]]
            gf.require(len(given) == len(set(given)), "repeated given in Sudoku unit")
        boards.append(board)
    gf.require(len(boards) == 50, "expected 50 indexed Sudoku boards")
    return boards


def shared_support(rows, missing, match3, stats):
    """Use one cache for all forced edges of a balanced unit."""
    def query(rest, available):
        # Row order is immaterial to existence, and removed digits cannot reappear.
        return match(tuple(sorted(row & available for row in rest)), available)

    @cache
    def match(rest, available):
        if not rest:
            return True
        if len(rest) == 3:
            graph = sum(1 << (3 * r + c) for r, row in enumerate(rest)
                        for c, bit in enumerate(edges(available)) if row & bit)
            return match3(graph)
        row = min(range(len(rest)), key=lambda i: rest[i].bit_count())
        return any(query(rest[:row] + rest[row + 1:], available ^ bit) for bit in edges(rest[row]))

    support = tuple(sum(bit for bit in edges(choices)
                        if query(rows[:row] + rows[row + 1:], missing ^ bit))
                    for row, choices in enumerate(rows))
    info = match.cache_info()
    stats["cache_hits"] += info.hits
    stats["cache_misses"] += info.misses
    stats["max_unit_cache_entries"] = max(stats["max_unit_cache_entries"], info.currsize)
    match.cache_clear()
    return support


def experiment(path, parent, previous):
    decision, domain = lazy.prepare_dispatch(parent)
    gf.require(parent["table_sha256"] == previous["parent_classifier_sha256"]
               and domain == previous["minor_domain"], "lazy dispatch does not replay")

    boards = read_boards(path)
    distinct_boards = tuple(dict.fromkeys(boards))
    cases = [case for board in distinct_boards for case in lazy.unit_cases(board)]
    oracle = [lazy.oracle(*case) for case in cases]
    expected = [support for support, _ in oracle]
    gf.require(all(all(mask for mask in support) for support in expected),
               "published board has an infeasible unit")

    counts = {}
    for name, policy, shared in (
        ("prior_lazy", "lazy", False),
        ("shared_lazy", "lazy", True),
        ("shared_parent_removed", "parent_removed", True),
        ("prior_packed", "packed", False),
        ("shared_packed", "packed", True),
    ):
        stats = Counter(minor_calls=0, parent_reads=0, fallbacks=0, permutation_checks=0)
        if shared:
            stats.update(cache_hits=0, cache_misses=0, max_unit_cache_entries=0)

        def match3(graph):
            return decision(graph, policy, stats)

        for (rows, missing), support in zip(cases, expected):
            actual = (shared_support(rows, missing, match3, stats) if shared
                      else lazy.cofactor_support(rows, missing, match3))
            gf.require(actual == support, f"unit support disagrees with suffix oracle: {name}")
        counts[name] = dict(stats, exact_units=len(cases))
    present = sum(mask.bit_count() for rows, _ in cases for mask in rows)
    supported = sum(mask.bit_count() for support in expected for mask in support)
    return {
        "source": {"reference": "https://projecteuler.net/problem=96", "snapshot": URL,
                   "sha256": DIGEST, "indexed_boards": len(boards), "distinct_boards": len(distinct_boards),
                   "units_per_board": len(lazy.UNITS)},
        "parent_classifier_sha256": parent["table_sha256"],
        "minor_domain": domain,
        "units": len(cases),
        "present_edges": present,
        "supported_edges": supported,
        "support_sha256": gf.digest(expected),
        "oracle_states": sum(states for _, states in oracle),
        "solvers": counts,
    }
