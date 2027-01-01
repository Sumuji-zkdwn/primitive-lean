"""Unlabelled finite streams -> repeatable tasks. No hypothesis sees the final split."""
from collections import Counter, defaultdict
import csv
from dataclasses import dataclass
from decimal import Decimal
import hashlib
import re
from tools.autonomy import generic_forge as gf

HASHES = {"font8x8_basic.h": "49d8df366296b203ca3211bc0672cf2a762135bf12710735b6292756b19dffd5",
          "seattle-weather.csv": "0845078a290b48e3149ab8639966824110a251db4e06fc144c06ebb534af23be"}


@dataclass(frozen=True)
class Task:
    name: str
    domain: str
    splits: tuple


def fonts(path):
    raw = re.findall(r"\{((?:\s*0x[0-9a-fA-F]{2},?){8})\s*\}", path.read_text())
    gf.require(len(raw) == 128, "font dimensions")
    groups = [[], [], []]
    seen = set()
    for i in range(33, 127):
        rows = tuple(int(v, 16) for v in raw[i].split(",") if v.strip())
        if rows in seen:
            continue
        seen.add(rows)
        split = (0, 0, 0, 1, 2)[(i-33) % 5]
        groups[split].extend(bitmap_strips([rows]))
    return groups


def bitmap_strips(bitmaps):
    return [[sum(((rows[y+dy] >> (x+dx)) & 1) << (3*dy+dx)
                 for dx in range(3) for dy in range(3)) for x in range(6)]
            for rows in bitmaps for y in range(6)]


def weather(path, field):
    with path.open() as f:
        rows = list(csv.DictReader(f))
    groups = [[Decimal(r[field]) for r in rows if r["date"][:4] in years]
              for years in (("2012", "2013"), ("2014",), ("2015",))]
    gf.require(list(map(len, groups)) == [731, 365, 365], "date split")
    cut = [sorted(groups[0])[len(groups[0])*i//4] for i in (1, 2, 3)]
    streams = []
    for seq in groups:
        q = [sum(v > c for c in cut) for v in seq]
        streams.append([[sum(v << (2*k) for k, v in enumerate(q[i:i+4]))
                         for i in range(len(q)-3)]])
    return streams


def derive(source, domain, groups):
    """Mine each missing-position relation plus two temporal/spatial shifts."""
    count, width = {"grid3": (9, 1), "signal4": (4, 2)}[domain]
    for k in range(count):
        mask = ((1 << width) - 1) << (k*width)
        splits = tuple(tuple((n & ~mask, n) for seq in rows for n in seq)
                       for rows in groups)
        yield Task(f"{source}/recover-{k}", domain, splits)
    for step in (1, 2):
        splits = tuple(tuple((x, y) for seq in rows for x, y in zip(seq, seq[step:]))
                       for rows in groups)
        yield Task(f"{source}/advance-{step}", domain, splits)


def validate(t):
    gf.require(type(t.name) is str and re.fullmatch(r"[a-zA-Z0-9_./-]{1,80}", t.name)
               and t.domain in gf.DOMAINS and len(t.splits) == 3, "task metadata")
    for split in t.splits:
        gf.require(8 <= len(split) <= 8192, "task size")
        for pair in split:
            gf.require(isinstance(pair, (list, tuple)) and len(pair) == 2
                       and all(type(v) is int and 0 <= v < gf.DOMAIN_SIZE[t.domain]
                               for v in pair), "task value")
    return t


def tasks(data, extra=None):
    for name, expected in HASHES.items():
        p = data / name
        gf.require(not p.is_symlink() and p.stat().st_size < 100000
                   and hashlib.sha256(p.read_bytes()).hexdigest() == expected, "data drift")
    out = list(derive("glyph", "grid3", fonts(data/"font8x8_basic.h")))
    for field in ("temp_max", "temp_min", "wind"):
        out.extend(derive(field, "signal4", weather(data/"seattle-weather.csv", field)))
    if extra is not None:
        rows = gf.read(extra)
        gf.require(type(rows) is list and 1 <= len(rows) <= 12, "extra task limit")
        for r in rows:
            gf.require(set(r) == {"name", "domain", "train", "dev", "test"}, "task format")
            out.append(Task(r["name"], r["domain"], tuple(r[k] for k in ("train", "dev", "test"))))
    gf.require(len({t.name for t in out}) == len(out), "duplicate task")
    return [validate(t) for t in out]


def baselines(train, test):
    """Simple completions and empirical lookup, using training labels only."""
    pairs = defaultdict(Counter)
    target = Counter()
    for x, y in train:
        pairs[x][y] += 1
        target[y] += 1
    mode = lambda c: min(c, key=lambda y:(-c[y], y))
    pred = {x:mode(counts) for x, counts in pairs.items()}
    fixed = mode(target)
    return {"constant": sum(y == fixed for _, y in test),
            "copy": sum(x == y for x, y in test),
            "empirical_lookup": sum(pred.get(x, x) == y for x, y in test)}
