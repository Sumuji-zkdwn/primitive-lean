"""Check how a newly constructed map behaves on its task's actual input support."""
from collections import Counter
import csv
from decimal import Decimal
from functools import reduce
import hashlib
from itertools import combinations
from operator import or_
import struct
import zlib

from tools.autonomy import generic_forge as gf
from tools.autonomy import forge_probes as probes, forge_recombination as rc, forge_residual as residual


CITY_HASH = "27219f1ca8dbd94c9b6f4b9f4f52ab2f1eb33dfdcf719cd9fc6481ed50b74549"
RETRO_HASH = "0ad090228c25af5ea07258a6ad79783f0601870097ccc77bfef11d3bdf12def7"
RETRO_COMMIT = "632d6bc35d5a9c10055ba13fa0ad8fa427c95bc3"
GENOME_HASH = "0891c00cc2d503f58e0c600ce5ee64e9c64b939525c70d5486bc46cbc7cb073e"
GENOME_SEQUENCE_HASH = "7d5621cd3b3e498d0c27fcca9d3d3c5168c7f3d3f9776f3005c7011bd90068ca"
GENOME_ACCESSION = "NC_045512.2"
ECA_RULES = (30, 110)
ECA_WIDTH = 256
ECA_STEPS = 24
FINITE_ALGORITHM_SPLIT = (96, 80, 80)
DIGITS_URL = "https://archive.ics.uci.edu/ml/machine-learning-databases/optdigits/"
DIGITS_FILES = {
    "optdigits.tra": (563639, "e1b683cc211604fe8fd8c4417e6a69f31380e0c61d4af22e93cc21e9257ffedd"),
    "optdigits.tes": (264712, "6ebb3d2fee246a4e99363262ddf8a00a3c41bee6014c373ed9d9216ba7f651b8"),
}
DIGITS_PER_SPLIT = 192
DIGITS_THRESHOLD = 8


def fixed_fill(train, n):
    """Preserve unchanged positions and predict a single joint mode for all other bits."""
    mask = reduce(or_, (x ^ y for x, y in train))
    counts = Counter(y & mask for _, y in train)
    v = min(counts, key=lambda y: (-counts[y], y))
    return mask, v, [(x & ~mask) | v for x in range(n)]


def scores(train, data, n):
    refs = probes.baselines(train, data)
    refs["fixed_fill"] = residual.correct(fixed_fill(train, n)[2], data)
    return refs


def check(row, lib, train, dev, ablate_all=False):
    """Hold weak proposals before opening the test labels. Do not update either vocabulary."""
    n = gf.DOMAIN_SIZE[row["domain"]]
    support = {x for split in (train, dev) for x, _ in split}
    table = row["verification"]["table"]
    mask, value, fixed = fixed_fill(train, n)
    baseline = scores(train, dev, n)
    baseline["parent_pool"] = residual.correct(rc.unpack(lib[row["old"]], n), dev)
    correct = residual.correct(table, dev)
    changes = {}
    a, b = row["parents"]
    for name in dict.fromkeys((a, b)):
        if not ablate_all and not name.startswith(("new/", "residual/")):
            continue
        alt = rc.apply(row["rule"], lib["identity" if a == name else a],
                       lib["identity" if b == name else b], (1 << n) - 1)
        vals = rc.unpack(alt, n)
        changes[name] = {"all": sum(u != v for u, v in zip(vals, table)),
                         "support": sum(vals[x] != table[x] for x in support),
                         "dev_exact": residual.correct(vals, dev)}
    reasons = []
    if all(table[x] == fixed[x] for x in support):
        reasons.append("FIXED_FILL_ON_SUPPORT")
    if changes and not any(c["support"] for c in changes.values()):
        reasons.append("NO_LEARNED_PARENT_EFFECT_ON_SUPPORT")
    if correct - max(baseline.values()) < max(2, (len(dev)+99)//100):
        reasons.append("NO_DEV_MARGIN")
    return {"status": "hold" if reasons else "review", "reasons": reasons,
            "inputs": len(support), "mask": mask, "fill": value,
            "ablation": changes, "dev_exact": correct, "references": baseline}


def genome_tasks(cache):
    """Use three separated regions of one pinned RefSeq as four-symbol streams."""
    path = cache / f"{GENOME_ACCESSION}.fasta"
    gf.require(path.is_file() and not path.is_symlink() and path.stat().st_size < 40000,
               "genome path")
    raw = path.read_bytes()
    gf.require(hashlib.sha256(raw).hexdigest() == GENOME_HASH, "genome snapshot drift")
    lines = raw.decode("ascii").splitlines()
    gf.require(lines and lines[0].startswith(">NC_045512.2 "), "genome accession")
    sequence = "".join(lines[1:])
    gf.require(len(sequence) == 29903 and set(sequence) == set("ACGT") and
               hashlib.sha256(sequence.encode()).hexdigest() == GENOME_SEQUENCE_HASH,
               "genome sequence drift")
    encode = {base: value for value, base in enumerate("ACGT")}
    starts = (0, 10000, 20000)
    groups = []
    for start in starts:
        symbols = [encode[base] for base in sequence[start:start+8195]]
        windows = [sum(value << (2*j) for j, value in enumerate(symbols[i:i+4]))
                   for i in range(len(symbols)-3)]
        groups.append([windows])
    tasks = [probes.validate(t) for t in
             probes.derive(f"ncbi/{GENOME_ACCESSION}", "signal4", groups)]
    source = {"repository": "NCBI RefSeq", "accession": GENOME_ACCESSION,
              "sha256": GENOME_HASH, "sequence_sha256": GENOME_SEQUENCE_HASH,
              "sequence_length": len(sequence), "alphabet": "A=0,C=1,G=2,T=3",
              "split_ranges": [[start, start+8195] for start in starts],
              "tasks": len(tasks), "reuse": "NCBI places no restrictions on molecular data; "
              "original submitter rights may still apply"}
    return tasks, source


def _eca_seed(tag):
    """Expand a deterministic integer tag into a fixed 256-bit initial condition."""
    x = 0x9e3779b97f4a7c15 ^ (tag * 0x5851f42d4c957f2d)
    value = 0
    for block in range(4):
        x = (x * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        value |= x << (64 * block)
    return value


def _eca_rows(rule, initial):
    """Run an elementary cellular automaton and pack adjacent cells as symbols 0..3."""
    mask = (1 << ECA_WIDTH) - 1
    state = initial & mask
    rows = []
    for _ in range(ECA_STEPS):
        bits = [(state >> i) & 1 for i in range(ECA_WIDTH)]
        symbols = [bits[2*i] | (bits[2*i+1] << 1) for i in range(ECA_WIDTH // 2)]
        rows.append([sum(symbols[(j+k) % len(symbols)] << (2*k) for k in range(4))
                     for j in range(len(symbols))])
        left = ((state << 1) & mask) | (state >> (ECA_WIDTH - 1))
        right = (state >> 1) | ((state & 1) << (ECA_WIDTH - 1))
        following = 0
        for i in range(ECA_WIDTH):
            code = (((left >> i) & 1) << 2) | (((state >> i) & 1) << 1) | ((right >> i) & 1)
            following |= ((rule >> code) & 1) << i
        state = following
    return rows


def eca_tasks():
    """Independent, generated splits from the public Rule 30 and Rule 110 definitions."""
    groups = [[row for rule in ECA_RULES
               for row in _eca_rows(rule, _eca_seed(10*split + rule))]
              for split in range(3)]
    tasks = [probes.validate(t) for t in probes.derive("eca30-110", "signal4", groups)]
    source = {"family": "elementary cellular automata", "rules": list(ECA_RULES),
              "local_rule": "(rule >> (4*left + 2*center + right)) & 1",
              "boundary": "cyclic", "width": ECA_WIDTH, "steps_per_rule": ECA_STEPS,
              "split_seed_tags": [[10*split + rule for rule in ECA_RULES]
                                  for split in range(3)],
              "seed_expansion": "four 64-bit LCG blocks from a tagged constant",
              "packing": "adjacent cell pairs, then cyclic four-symbol windows",
              "downloaded_data": False, "tasks": len(tasks)}
    return tasks, source


def finite_algorithm_tasks():
    """Use disjoint inputs from three public, exactly computable finite maps."""
    order = [(73*i + 19) % 256 for i in range(256)]
    cuts = (0, FINITE_ALGORITHM_SPLIT[0], sum(FINITE_ALGORITHM_SPLIT[:2]), 256)
    groups = [order[cuts[i]:cuts[i+1]] for i in range(3)]
    relations = (
        ("collatz-mod256", lambda x: x//2 if x % 2 == 0 else (3*x+1) % 256,
         "x/2 if even, otherwise (3x+1) mod 256"),
        ("gray-code", lambda x: x ^ (x >> 1), "x xor (x >> 1)"),
        ("affine-5x-plus-1", lambda x: (5*x+1) % 256, "(5x+1) mod 256"),
    )
    tasks = [probes.validate(probes.Task(
        "finite-algorithm/"+name, "signal4",
        tuple([(x, function(x)) for x in split] for split in groups)))
        for name, function, _ in relations]
    gf.require(len(set(order)) == 256 and [len(g) for g in groups] == [96, 80, 80],
               "finite algorithm split")
    source = {"family": "public finite algorithms", "domain": "integers modulo 256",
              "relations": {name: formula for name, _, formula in relations},
              "split_permutation": "(73*i+19) mod 256 for i=0..255",
              "split_sizes": list(FINITE_ALGORITHM_SPLIT), "downloaded_data": False,
              "tasks": len(tasks), "rights": "formula-generated; no copied dataset",
              "simple_reference": "evaluate the stated closed form directly"}
    return tasks, source


def _digit_bitmaps(path):
    size, digest = DIGITS_FILES[path.name]
    gf.require(path.is_file() and not path.is_symlink() and path.stat().st_size == size,
               "digit data size")
    data = path.read_bytes()
    gf.require(hashlib.sha256(data).hexdigest() == digest, "digit data drift")
    for line in data.splitlines():
        cells = [int(x) for x in line.split(b",")]
        gf.require(len(cells) == 65 and all(0 <= x <= 16 for x in cells[:64])
                   and 0 <= cells[64] <= 9, "digit data format")
        yield bytes(sum((cells[8*y+x] >= DIGITS_THRESHOLD) << x for x in range(8))
                    for y in range(8))


def digit_tasks(cache):
    """Hide individual pixels using UCI's writer-disjoint outer split."""
    original_train, original_test = (list(_digit_bitmaps(cache/name)) for name in DIGITS_FILES)
    dev = original_train[::5]
    train = [bitmap for i, bitmap in enumerate(original_train) if i % 5]
    # Drop exact binary duplicates across cohorts before selecting images.
    seen = set(map(bytes, residual.bitmap_rows(cache/"font8x8_basic.h")))
    seen.update(map(bytes, residual.bitmap_rows(cache/"font8x8_ext_latin.h")))
    seen.update(map(bytes, _retro_glyphs(cache/"tmssngr-8x8.png")))
    groups, distinct = [], []
    for images in (train, dev, original_test):
        fresh = set(images) - seen
        seen.update(fresh)
        distinct.append(len(fresh))
        selected = sorted(fresh, key=lambda bitmap: (hashlib.sha256(bitmap).digest(), bitmap))
        gf.require(len(selected) >= DIGITS_PER_SPLIT, "digit cohort too small")
        groups.append(probes.bitmap_strips(selected[:DIGITS_PER_SPLIT]))
    tasks = [probes.validate(t) for t in probes.derive("uci-optdigits", "grid3", groups)
             if "/recover-" in t.name]
    source = {
        "family": "UCI optical handwritten digits",
        "citation": "Alpaydin & Kaynak (1998), https://doi.org/10.24432/C50P49",
        "license": "CC BY 4.0", "files": {name: digest for name, (_, digest) in DIGITS_FILES.items()},
        "threshold": DIGITS_THRESHOLD, "development": "every fifth official training row from row 0",
        "test": "official test writers", "distinct_after_deduplication": distinct,
        "images_per_split": DIGITS_PER_SPLIT, "patches_per_image": 36, "tasks": len(tasks),
    }
    return tasks, source


def city_splits(cache):
    """Keep the Seattle thresholds and year boundaries fixed on New York."""
    source = cache / "weather.csv"
    gf.require(not source.is_symlink() and source.stat().st_size < 500000
               and hashlib.sha256(source.read_bytes()).hexdigest() == CITY_HASH, "city data drift")
    with source.open() as fh:
        rows = list(csv.DictReader(fh))
    locations = {k: [r for r in rows if r["location"] == k] for k in ("Seattle", "New York")}
    with (cache / "seattle-weather.csv").open() as fh:
        original = list(csv.DictReader(fh))
    gf.require([(r["date"], r["wind"]) for r in original] ==
               [(r["date"], r["wind"]) for r in locations["Seattle"]], "Seattle mismatch")
    gf.require([r["date"] for r in original] ==
               [r["date"] for r in locations["New York"]], "date mismatch")
    train = sorted(Decimal(r["wind"]) for r in original if r["date"] < "2014")
    cut = [train[len(train)*i//4] for i in (1, 2, 3)]
    series = [sum(Decimal(r["wind"]) > c for c in cut) for r in locations["New York"]]
    periods = (series[:731], series[731:1096], series[1096:])
    return [[sum(v << (2*j) for j, v in enumerate(seq[i:i+4]))
             for i in range(len(seq)-3)] for seq in periods]


def city_tasks(streams):
    tasks = []
    for i, j in combinations(range(4), 2):
        mask = (3 << (2*i)) | (3 << (2*j))
        splits = tuple([(y & ~mask, y) for y in seq] for seq in streams)
        tasks.append(probes.validate(probes.Task(f"newyork/wind-gap-{i}-{j}", "signal4", splits)))
    return tasks


def transfer(cache, streams, library):
    """Evaluate a frozen table, including both source and local training modes."""
    source = next(t for t in probes.tasks(cache) if t.name == "wind/recover-1")
    models = residual.simple_models(source)
    key = "residual/signal4/01"
    models[key] = rc.unpack(library[key], 256)
    local = [[(y & ~12, y) for y in seq] for seq in streams]
    models["seattle_fill"] = fixed_fill(source.splits[0], 256)[2]
    models["ny_fill"] = fixed_fill(local[0], 256)[2]
    models["adjacent_max"] = [x | (max(x & 3, (x >> 4) & 3) << 2) for x in range(256)]
    return [{"n": len(split), "exact": {k: residual.correct(v, split) for k, v in models.items()}}
            for split in local]


def _retro_glyphs(path):
    """Decode the pinned 2-bit indexed PNG without an image dependency."""
    gf.require(path.is_file() and not path.is_symlink() and path.stat().st_size < 10000,
               "retro font path")
    raw = path.read_bytes()
    gf.require(hashlib.sha256(raw).hexdigest() == RETRO_HASH and raw[:8] == b"\x89PNG\r\n\x1a\n",
               "retro font drift")
    chunks = {}
    compressed = bytearray()
    offset = 8
    while offset < len(raw):
        gf.require(offset + 12 <= len(raw), "truncated PNG")
        size = struct.unpack(">I", raw[offset:offset+4])[0]
        kind = raw[offset+4:offset+8]
        data = raw[offset+8:offset+8+size]
        crc = raw[offset+8+size:offset+12+size]
        gf.require(len(data) == size and len(crc) == 4 and
                   zlib.crc32(kind+data) & 0xffffffff == struct.unpack(">I", crc)[0],
                   "PNG chunk")
        if kind == b"IDAT":
            compressed.extend(data)
        else:
            chunks[kind] = data
        offset += 12+size
    gf.require(offset == len(raw) and chunks.get(b"IHDR") ==
               struct.pack(">IIBBBBB", 128, 48, 2, 3, 0, 0, 0), "retro PNG format")
    palette = chunks.get(b"PLTE", b"")
    gf.require([tuple(palette[i:i+3]) for i in range(0, len(palette), 3)] ==
               [(255, 255, 255), (214, 219, 255), (0, 0, 0)], "retro palette")
    scan = zlib.decompress(bytes(compressed))
    gf.require(len(scan) == 48*33 and all(scan[y*33] == 0 for y in range(48)),
               "retro PNG scanlines")
    pixels = []
    for y in range(48):
        line = scan[y*33+1:(y+1)*33]
        pixels.append([line[x//4] >> (6-2*(x % 4)) & 3 for x in range(128)])
    return [tuple(sum((pixels[8*(c//16)+y][8*(c%16)+x] == 2) << x for x in range(8))
                  for y in range(8)) for c in range(96)]


def retro_tasks(cache):
    """Make glyph-disjoint tasks from a font that was not used by either earlier layer."""
    prior = set(residual.bitmap_rows(cache/"font8x8_basic.h"))
    prior.update(residual.bitmap_rows(cache/"font8x8_ext_latin.h"))
    groups = [[], [], []]
    kept = []
    seen = set(prior)
    for code, glyph in enumerate(_retro_glyphs(cache/"tmssngr-8x8.png")):
        if glyph in seen:
            continue
        seen.add(glyph)
        kept.append(code)
        split = (0, 0, 0, 1, 2)[code % 5]
        groups[split].extend([[sum(((glyph[y+dy] >> (x+dx)) & 1) << (3*dy+dx)
                                   for dx in range(3) for dy in range(3))
                               for x in range(6)] for y in range(6)])
    gf.require(len(kept) == 76 and list(map(len, groups)) == [264, 96, 96],
               "retro cohort drift")
    tasks = [probes.validate(t) for t in probes.derive("tmssngr8x8", "grid3", groups)]
    source = {"repository": "tmssngr/8x8-bitmap-font", "commit": RETRO_COMMIT,
              "path": "8x8.png", "sha256": RETRO_HASH, "license": "OFL-1.1",
              "raw_glyphs": 96, "excluded_prior": 20,
              "split_glyphs": [44, 16, 16], "tasks": len(tasks)}
    return tasks, source
