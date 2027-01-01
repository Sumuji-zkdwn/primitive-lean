"""Independent branch of Forge. Extend the grammar, never change live receipts.

An operator is the full truth table on one finite domain, in bit-sliced form.
A rule is an ordered tuple of two-input Boolean tables, one per output bit.
Both become available as parents in the next round. Only typed data survives.
"""
from functools import cache, reduce
from itertools import product
from operator import or_
from tools.autonomy import generic_forge as gf, forge_bridge as bridge

WIDTH = {"grid3": 9, "signal4": 8}
CODE = "paired-bit-rewrites-v1"


def columns(values, width):
    result = [0]*width
    for i, x in enumerate(values):
        for j in range(width):
            if x >> j & 1:
                result[j] |= 1 << i
    return tuple(result)


def unpack(cols, n):
    return [sum(((col >> i) & 1) << j for j, col in enumerate(cols)) for i in range(n)]


def primitive(d, op, x):
    """Bit-sliced third implementation for breadth-first enumeration."""
    mask = (1 << gf.DOMAIN_SIZE[d])-1
    if d == "grid3":
        if op == "rotate_cw":
            return tuple(x[i] for i in (6, 3, 0, 7, 4, 1, 8, 5, 2))
        if op == "mirror_lr":
            return tuple(x[i] for i in (2, 1, 0, 5, 4, 3, 8, 7, 6))
        if op == "invert":
            return tuple(mask ^ v for v in x)
        if op == "shift_right":
            return (0, x[0], x[1], 0, x[3], x[4], 0, x[6], x[7])
        if op in ("neighbor_xor", "dilate"):
            y = []
            for i, v in enumerate(x):
                a = x[i-1] if i % 3 else 0
                b = x[i+1] if i % 3 < 2 else 0
                c = x[i-3] if i >= 3 else 0
                e = x[i+3] if i < 6 else 0
                y.append((v|a|b|c|e) if op == "dilate" else (v^a^b^c^e))
            return tuple(y)
    if d == "signal4":
        if op == "reverse":
            return x[6:]+x[4:6]+x[2:4]+x[:2]
        if op == "rotate_left":
            return x[2:]+x[:2]
        if op == "add_one":
            return tuple(v^x[i-1] if i%2 else mask^v for i, v in enumerate(x))
        if op == "delta_xor":
            return tuple(x[i]^x[(i+2)%8] for i in range(8))
        if op == "clip_top":
            return tuple(x[i+1] if i%2 == 0 else 0 for i in range(8))
        if op == "swap_pairs":
            return x[2:4]+x[:2]+x[6:]+x[4:6]
    raise ValueError("unknown primitive")


@cache
def execute(d, ops):
    if not ops:
        return columns(range(gf.DOMAIN_SIZE[d]), WIDTH[d])
    return primitive(d, ops[-1], execute(d, ops[:-1]))


def verify_primitives(d):
    # Equality on every legal single argument extends to all compositions by induction.
    for op in gf.DOMAINS[d]:
        data = unpack(execute(d, (op,)), gf.DOMAIN_SIZE[d])
        for x, v in enumerate(data):
            gf.require(v == gf.reference_primitive(d, op, x)
                       == gf.independent_primitive(d, op, x), "legacy bit-slice mismatch")


def legacy(d):
    """BFS to the official word-length limit. Compare exact tuples, not hashes."""
    verify_primitives(d)
    found = layer = {execute(d, ())}
    sizes = [1]
    for _ in range(gf.MAX_PROGRAM):
        layer = {primitive(d, op, x) for x in layer for op in gf.DOMAINS[d]}-found
        found = found | layer
        sizes.append(len(found))
    return found, sizes


def roots(d, g, m):
    """All verified seeds and all 64 x domain-seed one-rule rewrites."""
    words = {}
    def add(name, seq):
        words.setdefault(execute(d, tuple(seq)), name)
    add("identity", ())
    for op in gf.DOMAINS[d]:
        add("p:"+op, [op])
    seeds = [r for r in g["receipts"] if r["domain"] == d]
    for s in seeds:
        add(s["id"], s["program"])
    for r in m["rules"]:
        for s in seeds:
            seq = bridge.checked_rewrite(d, r["steps"], s["program"])
            if seq:
                add(r["id"]+"/"+s["id"], seq)
    return {name:table for table, name in words.items()}


def masks(x, y, all_bits):
    return (all_bits ^ (x|y), y & ~x, x & ~y, x & y)


def learn(a, b, expected, ones):
    """Best per-bit table by empirical Hamming loss. Ties keep parent A's bit."""
    out = []
    for x, y, target in zip(a, b, expected):
        code = 0
        for i, idx in enumerate(masks(x, y, ones)):
            balance = 2*(idx & target).bit_count() - idx.bit_count()
            if balance > 0 or (balance == 0 and i >= 2):
                code |= 1 << i
        out.append(code)
    return tuple(out)


def apply(rule, a, b, ones):
    gf.require(len(rule) == len(a) == len(b) and all(type(t) is int and 0 <= t < 16 for t in rule),
               "malformed binary rule")
    return tuple(reduce(or_, (v for k, v in enumerate(masks(x, y, ones)) if c>>k&1), 0)
                 for c, x, y in zip(rule, a, b))


def check(d, rule, a, b, table):
    """Independent per-state scalar check independent of the bit-sliced representation."""
    n = gf.DOMAIN_SIZE[d]
    va, vb = unpack(a, n), unpack(b, n)
    vc = []
    for x, y in zip(va, vb):
        z = 0
        for j, code in enumerate(rule):
            k = 2*((x>>j)&1) + ((y>>j)&1)
            z += ((code//(2**k))%2) * 2**j
        vc.append(z)
    gf.require(columns(vc, WIDTH[d]) == table, "new interpreter mismatch")
    gf.require(table != a and table != b and len(set(vc)) >= 2, "trivial result")
    witness = None
    if d == "signal4":
        # Every legacy letter commutes with rotating by two samples.
        swap = lambda x: ((x & 15)<<4) | (x>>4)
        for x in range(n):
            if vc[swap(x)] != swap(vc[x]):
                witness = {"x": x, "F_Rx":vc[swap(x)], "R_Fx":swap(vc[x])}
                break
    return {"n":n, "image":len(set(vc)), "half_turn_witness":witness, "table":vc}


class Examples:
    """Bit packing for exact-match and Hamming scoring on repeated observations."""
    def __init__(self, d, split):
        self.n = len(split)
        self.mask = (1 << self.n)-1
        self.y = columns([y for _, y in split], WIDTH[d])
        hist = [0]*gf.DOMAIN_SIZE[d]
        for i, (x, _) in enumerate(split):
            hist[x] |= 1<<i
        self.blocks = []
        for k in range(0, len(hist), 8):
            lut = [0]
            for h in hist[k:k+8]:
                lut += [v|h for v in lut]
            self.blocks.append(lut)
        self.memo = {0:0}

    def expand(self, table):
        def pull(c):
            if c not in self.memo:
                z = 0
                for blk, i in zip(self.blocks, c.to_bytes(len(self.blocks), "little")):
                    z |= blk[i]
                self.memo[c] = z
            return self.memo[c]
        return tuple(pull(c) for c in table)

    def score(self, pred):
        diff = [v^y for v, y in zip(pred, self.y)]
        return self.n-reduce(or_, diff).bit_count(), -sum(v.bit_count() for v in diff)


def shortlist(ex, library, width):
    code = {k:ex.expand(v) for k, v in library.items()}
    rank = sorted(code, key=lambda k:(ex.score(code[k]), k), reverse=True)
    # Preserve alternatives with different partial errors, not just the last winners.
    seen = set()
    chosen = []
    for key in rank:
        if code[key] not in seen:
            chosen.append(key)
            seen.add(code[key])
        if len(chosen) == width:
            break
    for key in [k for k in library if k.startswith("new/")][-5:]:
        if key not in chosen:
            chosen.append(key)
    return code, chosen


def proposals(d, train, dev, library, forbidden, meta, width=12):
    code, pool = shortlist(train, library, width)
    parent = pool[0]
    base = train.score(code[parent])[0]
    if base == train.n:
        return None, 0
    # Score candidates ONLY on train. Dev is used for an admission gate.
    n = gf.DOMAIN_SIZE[d]
    full = (1<<n)-1
    best = None
    measured = 0
    for a, b in product(pool, repeat=2):
        if a == b:
            continue
        inferred = learn(code[a], code[b], train.y, train.mask)
        for rule in dict.fromkeys([inferred]+list(meta)[-6:]):
            proposed = apply(rule, code[a], code[b], train.mask)
            measured += 1
            exact, neg_errors = train.score(proposed)
            if exact <= base:
                continue
            rank = (exact, neg_errors, int(rule in meta), -len(set(rule)), a, b, rule)
            if best and rank <= best[0]:
                continue
            table = apply(rule, library[a], library[b], full)
            if table in forbidden or table in library.values():
                continue
            if all(c in (0, full) for c in table):
                continue
            best = rank, rule, table, a, b
    if best is None:
        return None, measured
    rank, rule, table, a, b = best
    prev = dev.score(dev.expand(library[parent]))[0]
    current = dev.score(dev.expand(table))[0]
    if current - prev < max(2, (dev.n+99)//100):
        return None, measured
    return {"domain":d, "parents":[a, b], "rule":list(rule), "table_bits":table,
            "reuse_rule":meta.get(rule), "old":parent, "train":[base, rank[0], train.n],
            "dev":[prev, current, dev.n]}, measured
