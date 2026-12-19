"""Finite checks for the hypothetical admission of the elementary collapse 2 -> 3.

Positive words in permutations include inverses, by finiteness. A full orbit
of distinct ordered pairs thus conjugates one transposition to every other
one, generating S_256. Conjugating the collapse gives all elementary merges.
Any map first merges each fiber onto a representative, then applies a
permutation extending the bijection from representatives to outputs.

These are read-only Python checks. No Lean verdict or admission is implied.
"""
from collections import Counter, deque

N = 256
IDENTITY = bytes(range(N))
PAIR_COUNT = N * (N - 1)
# Bound runtime and storage on future alphabets. A partial search is never a proof.
MAX_PERMUTATIONS = 64
MAX_TABLES = 200_000
CANDIDATE = "candidate:rank255"
BASE_WORD = ("p:rotate_left", "e:ee9cca5e2f31a2e48f69401d",
             "e:8518173012edf0e77b393ecd", "e:c7fe5cbaba5fdf5f95f34194")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def collapse(a, b):
    table = bytearray(IDENTITY)
    table[a] = b
    return bytes(table)


def kernel_profiles(tables):
    """At maximal singular rank, the first singular letter fixes fiber sizes."""
    def profile(table):
        return {str(k): n for k, n in sorted(Counter(Counter(table).values()).items())}

    cap = max((r for t in tables.values() if (r := len(set(t))) < N), default=0)
    require(cap == 229, "expected pre-admission singular rank 229")
    maximal = {name: profile(t) for name, t in tables.items() if len(set(t)) == cap}
    # Send 1..27 to 0, fixing all other inputs.
    other = profile(bytes(0 if 1 <= x <= 27 else x for x in IDENTITY))
    return {"rank": cap, "maximal_letters": maximal, "alternative": other,
            "alternative_excluded": other not in maximal.values()}


def run(letters, word):
    """Read left to right, just as run in OperatorWordObservations does."""
    result = IDENTITY
    for symbol in word:
        require(symbol in letters, f"missing saturation witness letter {symbol}")
        result = result.translate(letters[symbol])
    return result


def group_witness(perms):
    base = run(perms, BASE_WORD)
    seen = set()
    lengths = []
    for x in IDENTITY:
        if x in seen:
            continue
        start = len(seen)
        while x not in seen:
            seen.add(x)
            x = base[x]
        lengths.append(len(seen) - start)
    require(sorted(lengths) == [1, 2, 253], "unexpected saturation witness cycle lengths")
    swap = IDENTITY
    for _ in range(253):
        swap = swap.translate(base)
    expected = bytearray(IDENTITY)
    expected[119], expected[221] = 221, 119
    require(swap == expected, "incorrect transposition witness")

    generators = list(dict.fromkeys(perms.values()))
    require(len(generators) <= MAX_PERMUTATIONS, "saturation permutation search budget exceeded")
    root = (2, 3)
    distances = {root: 0}
    queue = deque([root])
    while queue:
        a, b = queue.popleft()
        for g in generators:
            pair = (g[a], g[b])
            if pair not in distances:
                distances[pair] = distances[a, b] + 1
                queue.append(pair)
    require(len(distances) == PAIR_COUNT, "incomplete ordered-pair orbit")
    histogram = Counter(distances.values())
    return {"permutation_generators": list(perms), "transposition_word": list(BASE_WORD),
            "base_word_cycle_lengths": sorted(lengths), "power": 253, "transposition": [119, 221],
            "pair_orbit": len(distances),
            "pair_distance_histogram": {str(k): v for k, v in histogram.items()}}


def bounded_search(letters, target):
    """BFS on full tables. Shortest words have shortest prefixes, and
    composition cannot increase rank beyond either factor's rank.
    """
    # Aliases have identical transitions and the same unit cost.
    generators = {table: name for name, table in letters.items()}
    words = {IDENTITY: ()}
    frontier = [IDENTITY]
    stats = []
    for depth in range(1, 6):
        following = []
        singular = 0
        for prefix in frontier:
            for g, name in generators.items():
                result = prefix.translate(g)
                if result in words:
                    continue
                rank = len(set(result))
                if rank < N - 1:
                    continue
                require(len(words) < MAX_TABLES, "saturation word search budget exceeded")
                words[result] = words[prefix] + (name,)
                following.append(result)
                singular += rank == N - 1
        frontier = following
        stats.append({"length": depth, "new_rank256": len(frontier) - singular,
                      "new_rank255": singular, "cumulative": len(words)})

    reached = sum(collapse(a, b) in words for a in IDENTITY for b in IDENTITY if a != b)
    # Test length six without storing another layer.
    shortest = words.get(target)
    if shortest is None:
        shortest = next((words[prefix] + (name,) for prefix in frontier
                         for g, name in generators.items() if prefix.translate(g) == target), None)
    return stats, reached, shortest


def analyze(tables: dict[str, list[int]], candidate: list[int]) -> dict:
    """Check the named witnesses against a complete pre-generation-9 alphabet."""
    require(isinstance(tables, dict) and tables and CANDIDATE not in tables, "invalid pre-alphabet")
    perms = {}
    for name, values in [*tables.items(), (CANDIDATE, candidate)]:
        require(isinstance(name, str) and name, "invalid letter name")
        require(isinstance(values, (list, bytes, tuple)) and len(values) == N
                and all(type(y) is int and 0 <= y < N for y in values), f"invalid table {name}")
        if name == CANDIDATE:
            require(bytes(values) == collapse(2, 3), "expected elementary collapse 2 -> 3")
        else:
            rank = len(set(values))
            require(rank != N - 1, "rank 255 already present in pre-alphabet")
            if rank == N:
                perms[name] = bytes(values)

    conjugator = ("seed:reversible", "p:add_one")
    inverse = ("p:add_one",) * 3 + ("seed:reversible",)
    require(run(perms, inverse + conjugator) == IDENTITY, "incorrect inverse witness")
    letters = {**perms, CANDIDATE: bytes(candidate)}
    upper = inverse + (CANDIDATE,) + conjugator
    target = collapse(84, 87)
    require(run(letters, upper) == target, "incorrect collapse witness")
    group = group_witness(perms)
    stats, reached, shorter = bounded_search(letters, target)
    word = shorter or upper
    require(run(letters, word) == target, "shortest word replay failed")
    # Every such word uses the idempotent candidate, so a shorter word can be padded to six.
    return {"pre_admission_kernel_profiles": kernel_profiles(tables),
            "post_admission_singular_cap": len(set(candidate)),
            "group": group, "bounded": stats, "elementary_collapses_reached_le_5": reached,
            "elementary_collapses_unreached_le_5": PAIR_COUNT - reached,
            "example": {"collapse": [84, 87], "lower_bound": len(word), "upper_bound": len(word),
                        "exact_minimum_length": len(word), "depth6_found": shorter is not None,
                        "conjugating_word": list(conjugator), "inverse_word": list(inverse),
                        "word": list(word)}}
