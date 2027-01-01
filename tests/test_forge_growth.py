from collections import Counter
from copy import deepcopy
from itertools import permutations, product
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from tools.autonomy import generic_forge as gf
from tools.autonomy import forge_probes as probes, forge_recombination as r, forge_growth as g

BASE = Path("tests/fixtures/forge_growth/v1")
CACHE = Path(os.environ.get("FORGE_GROWTH_CACHE", ".forge-growth-cache"))
needs_data = unittest.skipUnless((CACHE / "generic-forge-state.json").is_file(), "run with pinned data cache")
needs_retro = unittest.skipUnless((CACHE / "tmssngr-8x8.png").is_file(), "fetch the retro cohort")
needs_genome = unittest.skipUnless((CACHE / "NC_045512.2.fasta").is_file(),
                                   "fetch the genome cohort")


class TestForgeGrowth(unittest.TestCase):
    def test_assignment_counts_on_every_three_by_three_graph(self):
        from tools.autonomy import forge_growth_assignment_count as counts
        from tools.autonomy import forge_growth_incremental_support as incremental

        orders = tuple(permutations(range(3)))
        for rows in product(range(8), repeat=3):
            expected = sum(all(mask & (1 << column) for mask, column in zip(rows, order))
                           for order in orders)
            support = incremental.alternating_support(rows, 7, Counter())
            with self.subTest(rows=rows):
                self.assertEqual(counts.ryser_count(rows), expected)
                self.assertEqual(counts.subset_count(rows, Counter()), expected)
                self.assertEqual(counts.component_count(rows, Counter()), expected)
                self.assertEqual(counts.component_count(support, Counter()), expected)

    def test_schema_factors_on_every_three_by_three_deletion(self):
        from tools.autonomy import forge_growth_schema_count as schema

        orders = tuple(permutations(range(3)))
        totals = {rows: sum(all(mask & (1 << col) for mask, col in zip(rows, order))
                            for order in orders)
                  for rows in product(range(8), repeat=3)}
        subsets = {mask: tuple(sub for sub in range(8) if sub & mask == sub) for mask in range(8)}
        stats = Counter()
        for parent, expected in totals.items():
            result, factors = schema.factor_step(parent, {}, stats)
            self.assertEqual(result, expected, parent)
            for child in product(*(subsets[mask] for mask in parent)):
                result, _ = schema.factor_step(child, factors, stats)
                self.assertEqual(result, totals[child], (parent, child))
        self.assertGreater(stats["factor_hits"], 0)

    def test_injection_counts_on_all_small_rectangular_graphs(self):
        from tools.autonomy import forge_growth_grouped_count as grouped
        from tools.autonomy import forge_growth_injection_count as injection
        from tools.autonomy import forge_growth_suffix_count as suffix

        for width, height in ((3, 2), (4, 3)):
            orders = tuple(permutations(range(width), height))
            expected = {
                rows: sum(all(mask & (1 << col) for mask, col in zip(rows, order))
                          for order in orders)
                for rows in product(range(1 << width), repeat=height)
            }
            leaves = tuple((rows, ()) for rows in expected)
            self.assertEqual([injection.column_count(rows, width) for rows in expected],
                             list(expected.values()))
            for policy in injection.POLICIES:
                outputs, _ = injection.evaluate(leaves, width, policy)
                self.assertEqual(outputs, list(expected.values()), policy)
            stats = Counter()
            self.assertEqual([grouped.grouped_count(rows, stats) for rows in expected],
                             list(expected.values()))
            self.assertEqual([suffix.suffix_count(rows, stats) for rows in expected],
                             list(expected.values()))
            self.assertGreater(stats["suffix_merges"], 0)
            self.assertGreater(stats["grouped_calls"], 0)
            if width == 3:
                trees = tuple(
                    (rows, tuple((child, ()) for child in expected
                                 if all(new & prior == new for new, prior in zip(child, rows))))
                    for rows in expected
                )
                for solve in (injection.count.subset_count, grouped.grouped_count, suffix.suffix_count):
                    outputs, _ = injection.evaluate(trees, width, "retained_factors", solve=solve)
                    self.assertEqual(outputs, [expected[rows] for parent, children in trees
                                               for rows in (parent, *(child for child, _ in children))])

    def test_root_primitives(self):
        for d in gf.DOMAINS:
            r.verify_primitives(d)

    def test_reference_random_compositions(self):
        import random
        rng = random.Random(18921)
        for d in gf.DOMAINS:
            for n in (0, 1, 2, 3, 4, 5, 6, 7, 8):
                word = tuple(rng.choices(gf.DOMAINS[d], k=n))
                actual = r.unpack(r.execute(d, word), gf.DOMAIN_SIZE[d])
                ref = [gf.apply_program(d, word, i, gf.independent_primitive)
                     for i in range(gf.DOMAIN_SIZE[d])]
                self.assertEqual(actual, ref)

    def test_luts(self):
        for t, x, y in product(range(16), range(2), range(2)):
            self.assertEqual(r.apply([t], (x,), (y,), 1), ((t>>(2*x+y))&1,))

    def test_empirical_optimality(self):
        for a, b, c in product(range(8), repeat=3):
            rule = r.learn([a], [b], [c], 7)
            loss = lambda m:(c^r.apply(m, [a], [b], 7)[0]).bit_count()
            self.assertEqual(loss(rule), min(loss([v]) for v in range(16)))

    def test_reject_malformed(self):
        for bad in ([16], [-1], [True], [0, 0], ["0"]):
            with self.assertRaises(ValueError):
                r.apply(bad, [0], [0], 1)
        for bad in (-1, True, 256, "0"):
            with self.assertRaises(ValueError):
                probes.validate(probes.Task("t", "signal4", ([ [bad, 0] ]*8,)*3))

    @needs_data
    def test_scalar_and_packed_scores(self):
        for t in probes.tasks(CACHE):
            ex = r.Examples(t.domain, t.splits[0])
            for op in gf.DOMAINS[t.domain]:
                packed = r.execute(t.domain, (op,))
                values = r.unpack(packed, gf.DOMAIN_SIZE[t.domain])
                exact = sum(values[x] == y for x, y in t.splits[0])
                self.assertEqual(ex.score(ex.expand(packed))[0], exact)

    @needs_data
    def test_source_integrity(self):
        with TemporaryDirectory() as td:
            for p in CACHE.iterdir():
                if p.name in probes.HASHES:
                    (Path(td)/p.name).write_bytes(p.read_bytes()+b" ")
            with self.assertRaises(ValueError):
                probes.tasks(Path(td))

    def test_checkpoints(self):
        with TemporaryDirectory() as td:
            p = Path(td)/"bad.json"
            p.write_text('{"history":[],"history":[1]}')
            with self.assertRaises(ValueError):
                g.read_state(p)
            q = Path(td)/"link"
            q.symlink_to(p)
            with self.assertRaises(ValueError):
                g.read_state(q)
        for x in (0, False, g.BUDGET+1):
            with self.assertRaises(ValueError):
                g.experiment(None, None, None, [], x)

    @needs_data
    def test_chain_and_all_derived_operators(self):
        state = g.read_state(BASE/"state.json")
        gs = gf.read(CACHE/"generic-forge-state.json")
        ms = gf.read(CACHE/"meta-forge-state.json")
        by_id = {q["id"]:q for q in gs["receipts"]}
        by_rule = {q["id"]:q for q in ms["rules"]}
        known = {}
        def values(d, k):
            if (d, k) in known:
                return known[d, k]
            if k == "identity":
                word = []
            elif k.startswith("p:"):
                word = [k[2:]]
            elif "/" in k:
                rid, seed = k.split("/")
                word = r.bridge.checked_rewrite(d, by_rule[rid]["steps"], by_id[seed]["program"])
            else:
                word = by_id[k]["program"]
            return [gf.apply_program(d, word, i, gf.reference_primitive)
                    for i in range(gf.DOMAIN_SIZE[d])]
        tip = gf.digest([state["header"], state["reach"]])
        height = 0
        for event in state["history"]:
            self.assertEqual(tip, event["previous"])
            tip = gf.digest({k:v for k, v in event.items() if k != "digest"})
            self.assertEqual(tip, event["digest"])
            for item in event["rows"]:
                if "stop" in item:
                    continue
                d = item["domain"]
                a, b = [values(d, k) for k in item["parents"]]
                predicted = [sum(1<<j for j, rule in enumerate(item["rule"])
                               if rule & (1<<(2*((x>>j)&1)+((y>>j)&1))))
                           for x, y in zip(a, b)]
                self.assertEqual(predicted, item["verification"]["table"])
                self.assertNotIn(predicted, known.values())
                known[d, item["id"]] = predicted
                height += any(item["replace_parent_by_identity"].values())
        self.assertGreater(height, 0)
        self.assertEqual(tip, g.read_state(BASE/"report.json")["history_tip"])
        bad = deepcopy(state)
        bad["history"][0]["rows"][0]["rule"][0] = True
        with self.assertRaises(ValueError):
            g.compare(bad, state)

    def test_halfturn(self):
        swap = lambda x: (x>>4)+((x%16)<<4)
        for op in gf.DOMAINS["signal4"]:
            p = lambda x: gf.reference_primitive("signal4", op, x)
            self.assertTrue(all(p(swap(i)) == swap(p(i)) for i in range(256)))
        for event in g.read_state(BASE/"state.json")["history"]:
            for item in event["rows"]:
                if "stop" in item or item["domain"] != "signal4":
                    continue
                cert = item["verification"]
                w = cert["half_turn_witness"]
                if w is not None:
                    a = cert["table"]
                    self.assertNotEqual(a[swap(w["x"])], swap(a[w["x"]]))

    @needs_data
    def test_replay_excludes_test_targets(self):
        t = probes.tasks(CACHE)[0]
        t2 = probes.Task(t.name, t.domain, (*t.splits[:2], [(1, 0)]*8))
        self.assertEqual(g.header({"receipts":[]}, {"rules":[]}, [], [t]),
                         g.header({"receipts":[]}, {"rules":[]}, [], [t2]))

    def test_identity_target_has_no_improvement(self):
        d = "signal4"
        samples = r.Examples(d, [(x, x) for x in range(20)])
        self.assertEqual(r.proposals(d, samples, samples, {"identity":r.execute(d, ())}, set(), {}),
                         (None, 0))


class TestResidual(unittest.TestCase):
    def test_residual_roundtrip(self):
        from tools.autonomy import forge_residual as rr
        source = list(range(256))
        patches = [(0, 3), (1, 8)]
        corrected = rr.apply(source, 3, patches)
        rr.check_rule(source, 3, patches, corrected)
        corrected[25] ^= 1
        with self.assertRaises(ValueError):
            rr.check_rule(source, 3, patches, corrected)
        for mask, mapping in [(1, [(0, 1), (0, 1)]), (256, [(0, 1)]), (31, [(0, 1)]),
                              (1, [(True, 1)]), (1, [(2, 1)]), (1, [(0, 0)])]:
            with self.assertRaises(ValueError):
                rr.apply(source, mask, mapping)

    def test_follow_up_uses_previous_layers(self):
        from tools.autonomy import forge_residual as rr
        after = g.read_state(BASE.parent/"v2/operators.json")
        prior = g.read_state(BASE/"state.json")
        library = {d:{} for d in gf.DOMAINS}
        for event in prior["history"]:
            for row in event["rows"]:
                if "id" in row:
                    d = row["domain"]
                    library[d][row["id"]] = r.columns(row["verification"]["table"], r.WIDTH[d])
        rr.install(after, library)
        self.assertEqual(sum(len(v) for v in library.values()), 15)
        with self.assertRaises(ValueError):
            rr.install(after, library)

    def test_blind_probe_does_not_select_on_test(self):
        from tools.autonomy import forge_growth_replay as runner
        def choose(label):
            d = "signal4"
            op = r.execute(d, ())
            lib = {d:{"identity":op, "p:swap_pairs":r.execute(d, ("swap_pairs",))}}
            examples = [(x & 63, (x & 63) | ((x & 48)<<2)) for x in range(128)]
            task = probes.Task("probe", d, (examples, examples, [(0, label)]*20))
            return runner.continuation(lib, {d:{}}, "verified-test-tip", [task])
        result = choose(0)
        self.assertEqual(result, choose(255))
        self.assertIn("id", result["decisions"][0])


class TestSupportScreen(unittest.TestCase):
    def test_joint_mode_preserves_visible_sites(self):
        from tools.autonomy import forge_growth_screen as screen
        mask, val, table = screen.fixed_fill([(1, 5), (2, 10), (3, 15), (1, 5)], 256)
        self.assertEqual((mask, val), (12, 4))
        self.assertEqual(table, [(x & ~12) | 4 for x in range(256)])
        self.assertEqual(screen.fixed_fill([(1, 5), (2, 10)], 256)[1], 4)
        self.assertEqual(screen.fixed_fill([(1, 1)], 256)[2], list(range(256)))

    def test_signal_with_real_parent_effect(self):
        from tools.autonomy import forge_growth_screen as screen
        d = "signal4"
        a = "new/signal4/01"
        vals = [x ^ 15 for x in range(256)]
        lib = {"identity": r.execute(d, ()), a: r.columns(vals, 8)}
        row = {"domain": d, "verification": {"table": vals}, "old": "identity",
               "parents": [a, "identity"], "rule": [12]*8}
        train = [(x, vals[x]) for x in range(16)]
        dev = [(x, vals[x]) for x in range(16, 32)]
        chk = screen.check(row, lib, train, dev)
        self.assertEqual(chk["status"], "review")
        self.assertEqual(chk["ablation"][a], {"all": 256, "support": 32, "dev_exact": 0})

    def test_replay_on_masked_inputs(self):
        from tools.autonomy import forge_growth_screen as screen
        report = g.read_state(BASE.parent/"v3/transfer.json")
        row = report["proposal"]["decisions"][0]
        table = row["verification"]["table"]
        self.assertEqual(table[:16], [x | 240 for x in range(16)])
        self.assertEqual(row["screen"]["status"], "hold")
        self.assertIn("FIXED_FILL_ON_SUPPORT", row["screen"]["reasons"])
        self.assertIn("NO_LEARNED_PARENT_EFFECT_ON_SUPPORT", row["screen"]["reasons"])
        for result in row["screen"]["ablation"].values():
            self.assertGreater(result["all"], 0)
            self.assertEqual(result["support"], 0)
        self.assertEqual(gf.digest(report["proposal"]), report["digest"])
        self.assertEqual(report["results"][0]["exact"]["fixed_fill"], 169)
        with TemporaryDirectory() as td:
            (Path(td)/"weather.csv").write_text("wrong")
            with self.assertRaises(ValueError):
                screen.city_splits(Path(td))

    def test_probe_keeps_ancestry_unchanged(self):
        from tools.autonomy import forge_growth_replay as runner
        d = "signal4"
        lib = {d: {"identity":r.execute(d, ()), "residual/toy":r.execute(d, ("swap_pairs",))}}
        rules = {d: {}}
        snapshot = deepcopy((lib, rules))
        examples = [(x & 63, (x & 63) | ((x & 48)<<2)) for x in range(128)]
        task = probes.Task("test", d, (examples, examples, examples))
        result = runner.propose(lib, rules, "tip", [task])
        self.assertIn("residual/toy", result["proposal"]["decisions"][0]["screen"]["ablation"])
        self.assertEqual(snapshot, (lib, rules))

    @needs_data
    @needs_retro
    def test_persistent_generation_replay_and_refusal(self):
        from tools.autonomy import forge_growth_replay as runner
        fixture = g.read_state(BASE.parent/"v4/generation.json")
        lib, rules, tip = runner.restore(CACHE)
        actual = runner.retro_generation(CACHE, lib, rules, tip)
        g.compare(actual, fixture)
        counts = ({d:len(v) for d, v in lib.items()}, {d:len(v) for d, v in rules.items()})
        self.assertEqual(runner.install_generation(fixture, lib, rules, tip), fixture["digest"])
        self.assertEqual(counts, ({d:len(v) for d, v in lib.items()},
                                  {d:len(v) for d, v in rules.items()}))
        self.assertEqual(fixture["admitted"], [])
        self.assertEqual(fixture["source"]["split_glyphs"], [44, 16, 16])
        row = fixture["probe"]["proposal"]["decisions"][0]
        self.assertEqual(row["screen"]["status"], "hold")
        self.assertGreater(row["screen"]["references"]["empirical_lookup"],
                           row["screen"]["dev_exact"])
        bad = deepcopy(fixture)
        bad["probe"]["proposal"]["decisions"][0]["verification"]["table"][0] ^= 1
        bad["digest"] = gf.digest({k:bad[k] for k in bad if k != "digest"})
        lib, rules, tip = runner.restore(CACHE)
        with self.assertRaises(ValueError):
            runner.install_generation(bad, lib, rules, tip)
        _, _, restored_tip = runner.restore(CACHE, BASE.parent/"v4/generation.json")
        self.assertEqual(restored_tip, fixture["digest"])

    @needs_data
    @needs_genome
    def test_second_persistent_generation_chain_and_refusal(self):
        from tools.autonomy import forge_growth_replay as runner, forge_growth_screen as screen
        first = g.read_state(BASE.parent/"v4/generation.json")
        fixture = g.read_state(BASE.parent/"v5/generation.json")
        tasks, source = screen.genome_tasks(CACHE)
        self.assertEqual([len(split) for split in tasks[0].splits], [8192, 8192, 8192])
        self.assertEqual([len(split) for split in tasks[-1].splits], [8190, 8190, 8190])
        self.assertEqual(source["split_ranges"], [[0, 8195], [10000, 18195], [20000, 28195]])
        lib, rules, tip = runner.restore(CACHE, BASE.parent/"v4/generation.json")
        actual = runner.genome_generation(CACHE, lib, rules, tip)
        g.compare(actual, fixture)
        counts = ({d:len(v) for d, v in lib.items()}, {d:len(v) for d, v in rules.items()})
        self.assertEqual(runner.install_generation(fixture, lib, rules, tip), fixture["digest"])
        self.assertEqual(counts, ({d:len(v) for d, v in lib.items()},
                                  {d:len(v) for d, v in rules.items()}))
        row = fixture["probe"]["proposal"]["decisions"][0]
        self.assertEqual(row["screen"]["status"], "hold")
        self.assertEqual(set(row["screen"]["ablation"]), {"p:rotate_left", "p:reverse"})
        self.assertGreater(row["screen"]["references"]["empirical_lookup"],
                           row["screen"]["dev_exact"])
        bad = deepcopy(fixture)
        bad["probe"]["proposal"]["decisions"][0]["verification"]["table"][0] ^= 1
        bad["digest"] = gf.digest({k:bad[k] for k in bad if k != "digest"})
        lib, rules, tip = runner.restore(CACHE, BASE.parent/"v4/generation.json")
        with self.assertRaises(ValueError):
            runner.install_generation(bad, lib, rules, tip)
        _, _, restored_tip = runner.restore(
            CACHE, [BASE.parent/"v4/generation.json", BASE.parent/"v5/generation.json"])
        self.assertEqual(restored_tip, fixture["digest"])
        self.assertEqual(first["digest"], fixture["parent"])

    @needs_data
    def test_third_generation_on_generated_cellular_automata(self):
        from tools.autonomy import forge_growth_replay as runner, forge_growth_screen as screen
        second = g.read_state(BASE.parent/"v5/generation.json")
        fixture = g.read_state(BASE.parent/"v6/generation.json")
        tasks, source = screen.eca_tasks()
        self.assertEqual([len(split) for split in tasks[0].splits], [6144, 6144, 6144])
        self.assertEqual([len(split) for split in tasks[-1].splits], [6048, 6048, 6048])
        self.assertEqual(source["rules"], [30, 110])
        ancestry = [BASE.parent/"v4/generation.json", BASE.parent/"v5/generation.json"]
        lib, rules, tip = runner.restore(CACHE, ancestry)
        actual = runner.eca_generation(lib, rules, tip)
        g.compare(actual, fixture)
        counts = ({d:len(v) for d, v in lib.items()}, {d:len(v) for d, v in rules.items()})
        self.assertEqual(runner.install_generation(fixture, lib, rules, tip), fixture["digest"])
        self.assertEqual(counts, ({d:len(v) for d, v in lib.items()},
                                  {d:len(v) for d, v in rules.items()}))
        self.assertEqual(fixture["admitted"], [])
        row = fixture["probe"]["proposal"]["decisions"][0]
        self.assertEqual(row["screen"]["status"], "hold")
        self.assertEqual(set(row["screen"]["ablation"]),
                         {"residual/signal4/01", "new/signal4/03"})
        removed = row["search_without_parent"]
        self.assertEqual(removed["residual/signal4/01"]["dev"], [1578, 1841, 6144])
        self.assertEqual(removed["new/signal4/03"]["dev"], [1529, 1851, 6144])
        self.assertFalse(any(result["same_full_table"] for result in removed.values()))
        self.assertIn("NO_DEV_MARGIN", row["screen"]["reasons"])
        self.assertGreater(row["screen"]["references"]["empirical_lookup"],
                           row["screen"]["dev_exact"])
        scores = fixture["probe"]["results"][0]["exact"]
        self.assertEqual((scores["candidate"], scores["fixed_fill"], scores["empirical_lookup"]),
                         (1833, 1828, 2025))
        bad = deepcopy(fixture)
        bad["probe"]["proposal"]["decisions"][0]["verification"]["table"][0] ^= 1
        bad["digest"] = gf.digest({k:bad[k] for k in bad if k != "digest"})
        lib, rules, tip = runner.restore(CACHE, ancestry)
        with self.assertRaises(ValueError):
            runner.install_generation(bad, lib, rules, tip)
        _, _, restored_tip = runner.restore(CACHE, ancestry+[BASE.parent/"v6/generation.json"])
        self.assertEqual(restored_tip, fixture["digest"])
        self.assertEqual(second["digest"], fixture["parent"])

    @needs_data
    def test_fourth_generation_on_public_finite_algorithms(self):
        from tools.autonomy import forge_growth_replay as runner, forge_growth_screen as screen
        previous = g.read_state(BASE.parent/"v6/generation.json")
        fixture = g.read_state(BASE.parent/"v7/generation.json")
        tasks, source = screen.finite_algorithm_tasks()
        self.assertEqual([len(split) for split in tasks[0].splits], [96, 80, 80])
        self.assertEqual(sum((list(split) for split in tasks[0].splits), []),
                         [(x, (x//2 if x % 2 == 0 else (3*x+1) % 256))
                          for x in [(73*i+19) % 256 for i in range(256)]])
        self.assertEqual(source["rights"], "formula-generated; no copied dataset")
        ancestry = [BASE.parent/f"v{i}/generation.json" for i in (4, 5, 6)]
        lib, rules, tip = runner.restore(CACHE, ancestry)
        actual = runner.finite_algorithm_generation(lib, rules, tip)
        g.compare(actual, fixture)
        counts = ({d:len(v) for d, v in lib.items()}, {d:len(v) for d, v in rules.items()})
        self.assertEqual(runner.install_generation(fixture, lib, rules, tip), fixture["digest"])
        self.assertEqual(counts, ({d:len(v) for d, v in lib.items()},
                                  {d:len(v) for d, v in rules.items()}))
        self.assertEqual(fixture["admitted"], [])
        row = fixture["probe"]["proposal"]["decisions"][0]
        self.assertEqual(row["task"], "finite-algorithm/affine-5x-plus-1")
        self.assertEqual(row["screen"]["status"], "review")
        self.assertEqual(set(row["screen"]["ablation"]), set(row["parents"]))
        self.assertTrue(all(result["dev"][1] < row["dev"][1]
                            for result in row["search_without_parent"].values()))
        scores = fixture["probe"]["results"][0]
        self.assertEqual((scores["exact"]["parent_pool"], scores["exact"]["candidate"],
                          scores["exact"]["closed_form"]), (6, 11, 80))
        self.assertEqual(scores["candidate_table_bytes_uint8"], 256)
        _, _, restored_tip = runner.restore(CACHE, ancestry+[BASE.parent/"v7/generation.json"])
        self.assertEqual(restored_tip, fixture["digest"])
        self.assertEqual(previous["digest"], fixture["parent"])

        # The arithmetic cohort's development screen permits review, but its exact
        # baseline and recorded test result still have to be replayed before re-entry.
        bad = deepcopy(fixture)
        bad["probe"]["results"][0]["exact"]["candidate"] = 80
        bad["admitted"] = [row["id"]]
        bad["digest"] = gf.digest({k: bad[k] for k in bad if k != "digest"})
        before = deepcopy((lib, rules))
        with TemporaryDirectory() as td:
            path = Path(td) / "generation.json"
            path.write_text(json.dumps(bad))
            with self.assertRaisesRegex(ValueError, "replay mismatch"):
                runner.replay_generation(CACHE, path, lib, rules, tip, 3)
        self.assertEqual((lib, rules), before)

    @needs_retro
    @unittest.skipUnless((CACHE / "optdigits.tra").is_file() and (CACHE / "optdigits.tes").is_file(),
                         "fetch the UCI optical digits cohort")
    def test_digit_generation_test_counts(self):
        from collections import Counter
        from tools.autonomy import forge_growth_screen as screen
        fixture = g.read_state(BASE.parent/"v8/generation.json")
        tasks, source = screen.digit_tasks(CACHE)
        row = fixture["probe"]["proposal"]["decisions"][0]
        self.assertEqual(source["distinct_after_deduplication"], [2972, 740, 1686])
        self.assertEqual(len(tasks), 9)
        self.assertEqual(fixture["admitted"], [])
        self.assertEqual(row["screen"]["ablation"]["new/grid3/06"]["support"], 0)
        task = next(t for t in tasks if t.name == row["task"])
        train, _, test = task.splits
        self.assertEqual([len(split) for split in task.splits], [6912]*3)
        bit_counts = Counter(x for x, y in train if x != y)
        totals = Counter(x for x, _ in train)
        mask = 1 << 8
        lookup = sum((x | (mask if 2*bit_counts[x] > totals[x] else 0)) == y for x, y in test)
        table = row["verification"]["table"]
        candidate = sum(table[x] == y for x, y in test)
        self.assertEqual((candidate, lookup), (4363, 5225))


    def test_shared_support_on_every_four_by_four_graph(self):
        from itertools import permutations
        from tools.autonomy import forge_growth_matching as matching
        from tools.autonomy import forge_growth_shared_support as shared

        permutations4 = [sum(1 << (4 * row + col) for row, col in enumerate(order))
                         for order in permutations(range(4))]
        stats = Counter()
        labels = tuple(map(matching.labels, range(512)))
        for graph in range(1 << 16):
            union = 0
            for mask in permutations4:
                if graph & mask == mask:
                    union |= mask
            rows = tuple((graph >> (4 * row)) & 15 for row in range(4))
            expected = tuple((union >> (4 * row)) & 15 for row in range(4))
            self.assertEqual(shared.shared_support(rows, 15, labels.__getitem__, stats), expected)
        self.assertGreater(stats["cache_hits"], 0)

    def test_deletion_only_support_on_every_three_by_three_transition(self):
        from itertools import permutations
        from tools.autonomy import forge_growth_incremental_support as incremental
        from tools.autonomy import forge_growth_matching_repair as repair
        from tools.autonomy import forge_growth_local_support as local_support

        patterns = [sum(1 << (3 * row + col) for row, col in enumerate(order))
                    for order in permutations(range(3))]
        rows_by_graph = [tuple((graph >> (3 * row)) & 7 for row in range(3))
                         for graph in range(512)]
        exact = []
        for graph in range(512):
            union = 0
            for pattern in patterns:
                if graph & pattern == pattern:
                    union |= pattern
            exact.append(rows_by_graph[union])

        stats = Counter()

        def solve(rows):
            return incremental.alternating_support(rows, 7, stats)

        checked = 0
        transitions = []
        expected = []
        for original, previous in enumerate(rows_by_graph):
            self.assertEqual(solve(previous), exact[original])
            smaller = original
            while True:
                self.assertEqual(incremental.narrow_support(rows_by_graph[smaller], previous,
                                                            exact[original], solve, stats), exact[smaller])
                transitions.append((previous, rows_by_graph[smaller]))
                expected.extend((exact[original], exact[smaller]))
                checked += 1
                if not smaller:
                    break
                smaller = (smaller - 1) & original
        self.assertEqual(checked, 3 ** 9)
        repair_stats = Counter()
        self.assertEqual(repair.evaluate(transitions, 7, repair_stats), expected)
        local_stats = Counter()
        self.assertEqual(repair.evaluate(transitions, 7, local_stats, affected_rows=local_support.affected_rows),
                         expected)
        self.assertGreater(local_stats["reused_cycle_rows"], 0)
        self.assertLess(local_stats["reachability_checks"], repair_stats["reachability_checks"])
        self.assertGreater(repair_stats["retained_matching_edges"], 0)
        self.assertGreater(stats["reused_support"], 0)
        self.assertGreater(stats["empty_row_shortcuts"], 0)
        with self.assertRaisesRegex(ValueError, "requires edge deletions"):
            incremental.narrow_support((3, 2), (1, 2), (1, 2), solve, stats)

    def test_rectangular_support_against_every_small_injection(self):
        from itertools import permutations, product
        from tools.autonomy import forge_growth_incremental_support as incremental
        from tools.autonomy import forge_growth_local_support as local
        from tools.autonomy import forge_growth_matching_repair as repair

        for shifts, workers in ((2, 3), (3, 4)):
            full = (1 << workers) - 1
            injections = tuple(tuple(1 << col for col in order)
                               for order in permutations(range(workers), shifts))
            exact = {}
            for rows in product(range(full + 1), repeat=shifts):
                supported = [0] * shifts
                for assignment in injections:
                    if all(mask & bit for mask, bit in zip(rows, assignment)):
                        for row, bit in enumerate(assignment):
                            supported[row] |= bit
                exact[rows] = tuple(supported)
                self.assertEqual(incremental.alternating_support(rows, full, Counter()), exact[rows])
            if shifts == 2:
                checked = 0
                for parent in exact:
                    state = repair.advance(parent, full, Counter(), affected_rows=local.affected_rows)
                    for child, support in exact.items():
                        if all(new & ~old == 0 for new, old in zip(child, parent)):
                            result = repair.advance(child, full, Counter(), state,
                                                    affected_rows=local.affected_rows)
                            self.assertEqual(result[1], support)
                            checked += 1
                self.assertEqual(checked, 3 ** 6)

    def test_branch_support_restores_feasibility_after_failed_sibling(self):
        from tools.autonomy import forge_growth_branch_support as branch
        from tools.autonomy import forge_growth_local_support as local
        from tools.autonomy import forge_growth_matching_repair as repair

        root = (3, 3, 4)
        dead = (1, 1, 4)
        live = (2, 1, 4)
        tree = (root, ((dead, ()), (live, ())))
        stats = Counter()
        self.assertEqual(branch.evaluate(tree, 7, stats, affected_rows=local.affected_rows),
                         [root, (0, 0, 0), live])
        self.assertEqual(stats["sibling_restores"], 1)
        self.assertEqual(stats["peak_checkpoints"], 2)
        root_state = repair.advance(root, 7, Counter())
        self.assertIsNone(repair.advance(dead, 7, Counter(), root_state)[2])
        with self.assertRaisesRegex(ValueError, "requires edge deletions"):
            repair.advance(live, 7, Counter(), (dead, (0, 0, 0), None))

    @needs_data
    @needs_retro
    @needs_genome
    @unittest.skipUnless((CACHE / "optdigits.tra").is_file() and (CACHE / "optdigits.tes").is_file(),
                         "fetch the UCI optical digits cohort")
    def test_matching_and_support_replay_and_resigned_tamper(self):
        from tools.autonomy import forge_growth_matching as matching, forge_growth_replay as runner

        orbits = matching.graph_orbits()
        self.assertEqual(sorted(x for orbit in orbits for x in orbit), list(range(512)))
        paths = [BASE.parent / f"v{i}/generation.json" for i in range(4, 10)]
        lib, rules, tip = runner.restore(CACHE, paths[:-1])
        before = deepcopy((lib, rules))
        next_tip, verified = runner.replay_generation(CACHE, paths[-1], lib, rules, tip, 5)
        self.assertEqual(next_tip, verified["digest"])
        result = verified["probe"]["matching"]
        self.assertEqual((result["winner"]["dev"], result["winner"]["test"]), (9, 5))
        self.assertEqual(result["references"]["exact_matching"]["test"], 9)
        output = int(result["winner"]["output_bits_hex"], 16)
        self.assertTrue(all(len({(output >> x) & 1 for x in orbit}) == 1 for orbit in orbits))
        self.assertFalse(result["winner"]["matches_inherited_table"])
        self.assertFalse(result["winner"]["matches_legacy_table"])
        self.assertEqual(result["without"]["parent_and_rule"]["changed_outputs"], 120)

        edge_path = BASE.parent / "v10/generation.json"
        with self.assertRaisesRegex(ValueError, "replayed matching checkpoint"):
            runner.replay_generation(CACHE, edge_path, lib, rules, next_tip, 6)
        edge_tip, lifted = runner.replay_generation(CACHE, edge_path, lib, rules, next_tip, 6, verified)
        self.assertEqual(edge_tip, lifted["digest"])
        experiment = lifted["probe"]["edge_support"]
        self.assertEqual(experiment["parent_classifier_sha256"], result["winner"]["table_sha256"])
        self.assertEqual(experiment["distinct_tables"], 4)
        filters = experiment["filters"]
        self.assertEqual(filters["inherited"]["lost_supported_edges"], 58368)
        self.assertEqual(filters["parent_removed"]["graphs_changed_from_inherited"], 63758)
        self.assertEqual(filters["no_isolated_minor"]["lost_supported_edges"], 0)
        self.assertEqual(filters["exact"]["exact_masks"], 65536)
        certified_path = BASE.parent / "v11/generation.json"
        certified_tip, certified = runner.replay_generation(
            CACHE, certified_path, lib, rules, edge_tip, 7, lifted)
        self.assertEqual(certified_tip, certified["digest"])
        self.assertEqual(certified["admitted"], [])
        evidence = certified["probe"]["certified_support"]
        self.assertEqual(evidence["certification"]["changed_routes"], 9)
        for name, fallbacks in [("certified_parent", 5400), ("parent_removed", 5823),
                               ("packed_cofactor", 0)]:
            scores = [group["solvers"][name] for group in evidence["counts"].values()]
            self.assertEqual(sum(row["exact_masks"] for row in scores), 4096)
            self.assertEqual(sum(row["fallbacks"] for row in scores), fallbacks)

        lazy_path = BASE.parent / "v12/generation.json"
        lazy_tip, lazy = runner.replay_generation(CACHE, lazy_path, lib, rules, certified_tip, 8, certified)
        self.assertEqual(lazy_tip, lazy["digest"])
        self.assertEqual(lazy["admitted"], [])
        result_lazy = lazy["probe"]["lazy_support"]
        routes = result_lazy["minor_domain"]["routes"]
        self.assertEqual(routes["lazy"]["partial_sha256"], routes["eager"]["partial_sha256"])
        self.assertEqual(routes["lazy"]["parent_reads"], 90)
        self.assertEqual(routes["lazy"]["fallbacks"], 126)
        self.assertEqual(routes["parent_removed"]["fallbacks"], 135)
        for name, parent_reads, fallbacks in [("eager", 34047, 4979), ("lazy", 3939, 4979),
                                                ("parent_removed", 0, 5731), ("packed", 0, 0)]:
            results = [group["solvers"][name] for group in result_lazy["counts"].values()]
            self.assertEqual(sum(row["exact_units"] for row in results), 1728)
            self.assertEqual(sum(row["parent_reads"] for row in results), parent_reads)
            self.assertEqual(sum(row["fallbacks"] for row in results), fallbacks)
        if (CACHE / "0096_sudoku.txt").is_file():
            from tools.autonomy import forge_growth_shared_support as shared

            shared_path = BASE.parent / "v13/generation.json"
            shared_tip, checkpoint = runner.replay_generation(CACHE, shared_path, lib, rules, lazy_tip, 9, lazy)
            self.assertEqual(shared_tip, checkpoint["digest"])
            self.assertEqual(checkpoint["admitted"], [])
            result_shared = checkpoint["probe"]["shared_support"]
            self.assertEqual(result_shared["units"], 1323)
            scores = result_shared["solvers"]
            self.assertLess(scores["shared_lazy"]["minor_calls"], scores["prior_lazy"]["minor_calls"])
            self.assertLess(scores["shared_lazy"]["fallbacks"], scores["shared_parent_removed"]["fallbacks"])
            incremental_path = BASE.parent / "v14/generation.json"
            incremental_tip, transferred = runner.replay_generation(
                CACHE, incremental_path, lib, rules, shared_tip, 10, checkpoint)
            self.assertEqual(incremental_tip, transferred["digest"])
            self.assertEqual(transferred["admitted"], [])
            cohorts = transferred["probe"]["incremental_support"]["cohorts"]
            for cohort in cohorts.values():
                solvers = cohort["solvers"]
                self.assertEqual(cohort["distinct_output_tables"], 1)
                self.assertGreater(cohort["distinct_infeasible_graphs"], 0)
                self.assertLess(solvers["incremental_lazy"]["edges_sent_to_solver"],
                                solvers["shared_lazy"]["edges_sent_to_solver"])
            repair_path = BASE.parent / "v15/generation.json"
            repair_tip, repaired = runner.replay_generation(CACHE, repair_path, lib, rules,
                                                             incremental_tip, 11, transferred)
            self.assertEqual(repair_tip, repaired["digest"])
            self.assertEqual(repaired["admitted"], [])
            cohorts_repair = repaired["probe"]["matching_repair"]["cohorts"]
            for cohort in cohorts_repair.values():
                solvers = cohort["solvers"]
                self.assertEqual(cohort["distinct_output_tables"], 1)
                self.assertEqual(solvers["repair"]["solver_calls"], solvers["support_only"]["solver_calls"])
                self.assertLess(solvers["repair"]["augment_edge_visits"],
                                solvers["support_only"]["augment_edge_visits"])
                self.assertGreater(solvers["learned"]["parent_reads"], 0)
            local_path = BASE.parent / "v16/generation.json"
            local_tip, verified_local = runner.replay_generation(CACHE, local_path, lib, rules, repair_tip, 12, repaired)
            self.assertEqual(local_tip, verified_local["digest"])
            self.assertEqual(verified_local["admitted"], [])
            local_cohorts = verified_local["probe"]["local_support"]["cohorts"]
            for cohort in local_cohorts.values():
                solvers = cohort["solvers"]
                self.assertEqual(cohort["distinct_output_tables"], 1)
                self.assertEqual(solvers["local_cycles"]["augment_edge_visits"],
                                 solvers["full_cycles"]["augment_edge_visits"])
                self.assertLessEqual(solvers["local_cycles"]["reachability_checks"],
                                     solvers["full_cycles"]["reachability_checks"])
            self.assertGreater(local_cohorts["12"]["solvers"]["local_cycles"]["reused_cycle_rows"], 0)
            branch_path = BASE.parent / "v17/generation.json"
            branch_tip, branched = runner.replay_generation(CACHE, branch_path, lib, rules,
                                                              local_tip, 13, verified_local)
            self.assertEqual(branch_tip, branched["digest"])
            self.assertEqual(branched["admitted"], [])
            cohorts_branch = branched["probe"]["branch_support"]["cohorts"]
            for cohort in cohorts_branch.values():
                solvers = cohort["solvers"]
                self.assertEqual(cohort["distinct_output_tables"], 1)
                self.assertGreater(cohort["distinct_infeasible_graphs"], 0)
                self.assertGreater(solvers["local_cycles"]["sibling_restores"], 0)
                self.assertLess(solvers["local_cycles"]["reachability_checks"],
                                solvers["full_cycles"]["reachability_checks"])
            shift_path = BASE.parent / "v18/generation.json"
            shift_tip, shifted = runner.replay_generation(CACHE, shift_path, lib, rules,
                                                           branch_tip, 14, branched)
            self.assertEqual(shift_tip, shifted["digest"])
            self.assertEqual(shifted["admitted"], [])
            cohorts_shift = shifted["probe"]["shift_support"]["cohorts"]
            for cohort in cohorts_shift.values():
                solvers = cohort["solvers"]
                self.assertEqual(cohort["distinct_output_tables"], 1)
                self.assertGreater(cohort["distinct_infeasible_graphs"], 0)
                self.assertEqual(solvers["local"]["augment_edge_visits"],
                                 solvers["full"]["augment_edge_visits"])
                self.assertLess(solvers["local"]["reachability_checks"],
                                solvers["full"]["reachability_checks"])
                self.assertLess(solvers["local"]["augment_edge_visits"],
                                solvers["support_only"]["augment_edge_visits"])
                self.assertLess(solvers["local"]["edges_sent_to_solver"],
                                solvers["padded"]["edges_sent_to_solver"])
            count_path = BASE.parent / "v19/generation.json"
            count_tip, counted = runner.replay_generation(CACHE, count_path, lib, rules,
                                                           shift_tip, 15, shifted)
            self.assertEqual(count_tip, counted["digest"])
            self.assertEqual(counted["admitted"], [])
            cohorts_count = counted["probe"]["assignment_count"]["cohorts"]
            for cohort in cohorts_count.values():
                solvers = cohort["solvers"]
                self.assertEqual(cohort["distinct_output_tables"], 1)
                self.assertGreater(solvers["retained_support"]["sibling_restores"], 0)
                self.assertLess(solvers["retained_support"]["augment_edge_visits"],
                                solvers["cold_support"]["augment_edge_visits"])
            schema_path = BASE.parent / "v20/generation.json"
            schema_tip, inferred = runner.replay_generation(CACHE, schema_path, lib, rules, count_tip, 16, counted)
            self.assertEqual(schema_tip, inferred["digest"])
            self.assertEqual(inferred["admitted"], [])
            cohorts_schema = inferred["probe"]["schema_count"]["cohorts"]
            for cohort in cohorts_schema.values():
                solvers = cohort["solvers"]
                self.assertEqual(cohort["distinct_output_tables"], 1)
                self.assertGreater(cohort["distinct_infeasible_graphs"], 0)
                self.assertGreater(solvers["retained_factors"]["factor_hits"], 0)
                self.assertEqual(solvers["retained_factors"]["augment_edge_visits"],
                                 solvers["retained_support"]["augment_edge_visits"])
                self.assertLess(solvers["retained_factors"]["subset_states"],
                                solvers["retained_support"]["subset_states"])
            injection_path = BASE.parent / "v21/generation.json"
            injection_tip, rectangular = runner.replay_generation(
                CACHE, injection_path, lib, rules, schema_tip, 17, inferred)
            self.assertEqual(injection_tip, rectangular["digest"])
            self.assertEqual(rectangular["admitted"], [])
            cohorts_injection = rectangular["probe"]["injection_count"]["cohorts"]
            for cohort in cohorts_injection.values():
                solvers = cohort["solvers"]
                self.assertEqual(cohort["distinct_output_tables"], 1)
                self.assertGreater(cohort["distinct_infeasible_graphs"], 0)
                self.assertGreater(solvers["retained_factors"]["factor_hits"], 0)
                self.assertEqual(solvers["retained_factors"]["augment_edge_visits"],
                                 solvers["support_without_factors"]["augment_edge_visits"])
                self.assertLess(solvers["retained_factors"]["subset_states"],
                                solvers["support_without_factors"]["subset_states"])
            grouped_path = BASE.parent / "v22/generation.json"
            grouped_tip, grouped = runner.replay_generation(
                CACHE, grouped_path, lib, rules, injection_tip, 18, rectangular)
            self.assertEqual(grouped_tip, grouped["digest"])
            self.assertEqual(grouped["admitted"], [])
            cohorts_grouped = grouped["probe"]["grouped_count"]["cohorts"]
            for cohort in cohorts_grouped.values():
                self.assertEqual(cohort["distinct_output_tables"], 1)
                parent = cohort["solvers"]["parent"]
                retained = cohort["solvers"]["grouped_with_factors"]
                cold = cohort["solvers"]["grouped_without_factors"]
                self.assertGreater(retained["factor_hits"], 0)
                self.assertEqual(retained["factor_hits"], parent["factor_hits"])
                self.assertLess(retained["subset_states"], parent["subset_states"])
                self.assertLess(retained["subset_states"], cold["subset_states"])

            suffix_path = BASE.parent / "v23/generation.json"
            suffix_tip, suffixed = runner.replay_generation(
                CACHE, suffix_path, lib, rules, grouped_tip, 19, grouped)
            self.assertEqual(suffix_tip, suffixed["digest"])
            self.assertEqual(suffixed["admitted"], [])
            for cohort in suffixed["probe"]["suffix_count"]["cohorts"].values():
                self.assertEqual(cohort["distinct_output_tables"], 1)
                parent = cohort["solvers"]["parent"]
                retained = cohort["solvers"]["suffix_with_factors"]
                cold = cohort["solvers"]["suffix_without_factors"]
                self.assertGreater(retained["suffix_merges"], 0)
                self.assertEqual(retained["factor_hits"], parent["factor_hits"])
                self.assertLess(retained["subset_states"], parent["subset_states"])
                self.assertLess(retained["subset_states"], cold["subset_states"])

            suffixed["probe"]["suffix_count"]["cohorts"]["late_merge/8x12"]["solvers"][
                "suffix_with_factors"]["suffix_merges"] += 1
            suffixed["digest"] = gf.digest({k: v for k, v in suffixed.items() if k != "digest"})
            with TemporaryDirectory() as td:
                path = Path(td) / "generation.json"
                path.write_text(json.dumps(suffixed))
                with self.assertRaisesRegex(ValueError, "replay mismatch"):
                    runner.replay_generation(CACHE, path, lib, rules, grouped_tip, 19, grouped)

            cohorts_grouped["shared/8x12"]["solvers"]["grouped_with_factors"]["merged_columns"] += 1
            grouped["digest"] = gf.digest({k: v for k, v in grouped.items() if k != "digest"})
            with TemporaryDirectory() as td:
                path = Path(td) / "generation.json"
                path.write_text(json.dumps(grouped))
                with self.assertRaisesRegex(ValueError, "replay mismatch"):
                    runner.replay_generation(CACHE, path, lib, rules, injection_tip, 18, rectangular)

            cohorts_injection["shared/8x12"]["solvers"]["retained_factors"]["factor_hits"] += 1
            rectangular["digest"] = gf.digest({k: v for k, v in rectangular.items() if k != "digest"})
            with TemporaryDirectory() as td:
                path = Path(td) / "generation.json"
                path.write_text(json.dumps(rectangular))
                with self.assertRaisesRegex(ValueError, "replay mismatch"):
                    runner.replay_generation(CACHE, path, lib, rules, schema_tip, 17, inferred)

            cohorts_schema["separate/12"]["solvers"]["retained_factors"]["factor_hits"] += 1
            inferred["digest"] = gf.digest({k: v for k, v in inferred.items() if k != "digest"})
            with TemporaryDirectory() as td:
                path = Path(td) / "generation.json"
                path.write_text(json.dumps(inferred))
                with self.assertRaisesRegex(ValueError, "replay mismatch"):
                    runner.replay_generation(CACHE, path, lib, rules, count_tip, 16, counted)

            cohorts_count["one_way/12"]["counts_sha256"] = "0" * 64
            counted["digest"] = gf.digest({k: v for k, v in counted.items() if k != "digest"})
            with TemporaryDirectory() as td:
                path = Path(td) / "generation.json"
                path.write_text(json.dumps(counted))
                with self.assertRaisesRegex(ValueError, "replay mismatch"):
                    runner.replay_generation(CACHE, path, lib, rules, shift_tip, 15, shifted)

            cohorts_shift["8x12"]["solvers"]["local"]["retained_matching_edges"] += 1
            shifted["digest"] = gf.digest({k: v for k, v in shifted.items() if k != "digest"})
            with TemporaryDirectory() as td:
                path = Path(td) / "generation.json"
                path.write_text(json.dumps(shifted))
                with self.assertRaisesRegex(ValueError, "replay mismatch"):
                    runner.replay_generation(CACHE, path, lib, rules, branch_tip, 14, branched)

            cohorts_branch["8"]["solvers"]["local_cycles"]["sibling_restores"] += 1
            branched["digest"] = gf.digest({k: v for k, v in branched.items() if k != "digest"})
            with TemporaryDirectory() as td:
                path = Path(td) / "generation.json"
                path.write_text(json.dumps(branched))
                with self.assertRaisesRegex(ValueError, "replay mismatch"):
                    runner.replay_generation(CACHE, path, lib, rules, local_tip, 13, verified_local)

            local_cohorts["16"]["solvers"]["local_cycles"]["reused_cycle_rows"] += 1
            verified_local["digest"] = gf.digest({k: v for k, v in verified_local.items() if k != "digest"})
            with TemporaryDirectory() as td:
                path = Path(td) / "generation.json"
                path.write_text(json.dumps(verified_local))
                with self.assertRaisesRegex(ValueError, "replay mismatch"):
                    runner.replay_generation(CACHE, path, lib, rules, repair_tip, 12, repaired)

            cohorts_repair["8"]["solvers"]["repair"]["retained_matching_edges"] += 1
            repaired["digest"] = gf.digest({k: v for k, v in repaired.items() if k != "digest"})
            with TemporaryDirectory() as td:
                path = Path(td) / "generation.json"
                path.write_text(json.dumps(repaired))
                with self.assertRaisesRegex(ValueError, "replay mismatch"):
                    runner.replay_generation(CACHE, path, lib, rules, incremental_tip, 11, transferred)

            cohorts["8"]["solvers"]["incremental_lazy"]["minor_calls"] += 1
            transferred["digest"] = gf.digest({k: v for k, v in transferred.items() if k != "digest"})
            with TemporaryDirectory() as td:
                path = Path(td) / "generation.json"
                path.write_text(json.dumps(transferred))
                with self.assertRaisesRegex(ValueError, "replay mismatch"):
                    runner.replay_generation(CACHE, path, lib, rules, shared_tip, 10, checkpoint)

            result_shared["support_sha256"] = "0" * 64
            checkpoint["digest"] = gf.digest({k: v for k, v in checkpoint.items() if k != "digest"})
            with TemporaryDirectory() as td:
                path = Path(td) / "generation.json"
                path.write_text(json.dumps(checkpoint))
                with self.assertRaisesRegex(ValueError, "replay mismatch"):
                    runner.replay_generation(CACHE, path, lib, rules, lazy_tip, 9, lazy)
                path.write_bytes((CACHE / shared.FILE).read_bytes() + b"0")
                with self.assertRaisesRegex(ValueError, "snapshot mismatch"):
                    shared.read_boards(path)

        routes["lazy"]["partial_sha256"] = "0" * 64
        lazy["digest"] = gf.digest({k: v for k, v in lazy.items() if k != "digest"})
        with TemporaryDirectory() as td:
            path = Path(td) / "generation.json"
            path.write_text(json.dumps(lazy))
            with self.assertRaisesRegex(ValueError, "replay mismatch"):
                runner.replay_generation(CACHE, path, lib, rules, certified_tip, 8, certified)

        evidence["certification"]["changed_routes"] = 0
        certified["digest"] = gf.digest({k: v for k, v in certified.items() if k != "digest"})
        with TemporaryDirectory() as td:
            path = Path(td) / "generation.json"
            path.write_text(json.dumps(certified))
            with self.assertRaisesRegex(ValueError, "replay mismatch"):
                runner.replay_generation(CACHE, path, lib, rules, edge_tip, 7, lifted)

        lifted["probe"]["edge_support"]["parent_classifier_sha256"] = "0" * 64
        lifted["digest"] = gf.digest({k: v for k, v in lifted.items() if k != "digest"})
        with TemporaryDirectory() as td:
            path = Path(td) / "generation.json"
            path.write_text(json.dumps(lifted))
            with self.assertRaisesRegex(ValueError, "replay mismatch"):
                runner.replay_generation(CACHE, path, lib, rules, next_tip, 6, verified)

        result["winner"]["output_bits_hex"] = f"{output ^ 1:0128x}"
        verified["digest"] = gf.digest({k: v for k, v in verified.items() if k != "digest"})
        with TemporaryDirectory() as td:
            path = Path(td) / "generation.json"
            path.write_text(json.dumps(verified))
            with self.assertRaisesRegex(ValueError, "replay mismatch"):
                runner.replay_generation(CACHE, path, lib, rules, tip, 5)
        self.assertEqual((lib, rules), before)


if __name__ == "__main__":
    unittest.main()
