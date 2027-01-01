"""Reuse supported edges outside the affected assignment components."""
from collections import Counter
from hashlib import sha256
from itertools import chain

from tools.autonomy import forge_growth_incremental_support as incremental
from tools.autonomy import forge_growth_lazy_support as lazy
from tools.autonomy import forge_growth_matching_repair as repair
from tools.autonomy import forge_growth_shared_support as shared
from tools.autonomy import generic_forge as gf

REFERENCE = "https://www.csplib.org/Problems/prob026/"
TEAM_COUNTS = (12, 16)
SEEDS = 40
ATTEMPTS = 16


def affected_rows(rows, prior_support):
    """Find old support components containing a deleted supported edge."""
    active = [i for i, (new, old) in enumerate(zip(rows, prior_support)) if new != old]
    pending = {i: mask for i, mask in enumerate(prior_support) if rows[i] == mask}
    columns = 0
    for row in active:
        columns |= prior_support[row]
    while pending:
        linked = [i for i, mask in pending.items() if mask & columns]
        if not linked:
            break
        active.extend(linked)
        for row in linked:
            columns |= pending.pop(row)
    return active


def tournament_histories(team_count):
    """Project legal partial round-robin schedules onto one week's slot domains."""
    size = team_count // 2
    full = (1 << size) - 1
    ring = list(range(team_count))
    rounds = []
    for _ in range(team_count - 1):
        rounds.append(tuple(zip(ring[:size], reversed(ring[size:]))))
        ring[1:] = ring[-1:] + ring[1:-1]
    histories = {}
    for seed in range(SEEDS):
        for target, matches in enumerate(rounds):
            uses = [[0] * size for _ in ring]
            path = [(full,) * size]
            for week in range(target):
                for attempt in range(ATTEMPTS):
                    periods = sorted(range(size), key=lambda slot: sha256(
                        f"forge-tournament/v1/{team_count}/{seed}/{week}/{attempt}/{slot}"
                        .encode()).digest())
                    placed = tuple(zip(rounds[week], periods))
                    if all(uses[a][slot] < 2 and uses[b][slot] < 2 for (a, b), slot in placed):
                        break
                else:
                    break
                for (a, b), slot in placed:
                    uses[a][slot] += 1
                    uses[b][slot] += 1
                rows = tuple(sum(1 << slot for slot in range(size)
                                 if uses[a][slot] < 2 and uses[b][slot] < 2)
                             for a, b in matches)
                if rows != path[-1]:
                    path.append(rows)
            histories.setdefault(tuple(path), None)
    return tuple(histories)


def experiment(parent, previous):
    decision, domain = lazy.prepare_dispatch(parent)
    gf.require(parent["table_sha256"] == previous["parent_classifier_sha256"]
               and domain == previous["minor_domain"], "matching repair parent does not replay")
    cohorts = {}
    for team_count in TEAM_COUNTS:
        full = (1 << (team_count // 2)) - 1
        histories = tournament_histories(team_count)
        snapshots = tuple(chain.from_iterable(histories))
        exact = {rows: lazy.oracle(rows, full)[0] for rows in dict.fromkeys(snapshots)}
        expected = [exact[rows] for rows in snapshots]
        counts = {}
        tables = set()
        for policy in ("local_cycles", "full_cycles", "cold", "lazy", "parent_removed", "packed"):
            stats = Counter()
            if policy == "local_cycles":
                actual = repair.evaluate(histories, full, stats, affected_rows=affected_rows)
            elif policy == "full_cycles":
                actual = repair.evaluate(histories, full, stats)
            elif policy == "cold":
                actual = incremental.evaluate(histories, full, incremental.alternating_support, False, stats)
            else:
                def support(rows, available, stats):
                    return shared.shared_support(rows, available,
                                                 lambda graph: decision(graph, policy, stats), stats)
                actual = incremental.evaluate(histories, full, support, True, stats)
            gf.require(actual == expected, f"tournament support disagrees with suffix oracle: {policy}")
            tables.add(tuple(actual))
            counts[policy] = dict(stats, exact_snapshots=len(actual))
        cohorts[str(team_count)] = {
            "histories_sha256": gf.digest(histories), "support_sha256": gf.digest(expected),
            "distinct_histories": len(histories), "distinct_graphs": len(exact),
            "distinct_infeasible_graphs": sum(not any(support) for support in exact.values()),
            "distinct_output_tables": len(tables), "solvers": counts,
        }
    return {"source": {"reference": REFERENCE, "team_counts": list(TEAM_COUNTS),
                       "seeds": SEEDS, "attempts_per_week": ATTEMPTS},
            "parent_classifier_sha256": parent["table_sha256"], "minor_domain": domain,
            "cohorts": cohorts}
