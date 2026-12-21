# Forge open growth

This draft extends the operator language of Generic Forge and the rule vocabulary of Meta Forge in a separate Python replay. It tests whether a new operation can help on a task the developer did not select as the winner. The task families and selection criteria are still human designed. No Lean receipt, production branch, ledger limit or existing schedule changes here.

## Reproduction

Use Python 3.12 from the repository root. The core uses only the standard library. The optional exhaustive benchmark uses NumPy 2.3.5.

```sh
export FORGE_GROWTH_CACHE="$(mktemp -d)/inputs"
python3 -m tools.autonomy.forge_growth_replay fetch --with-city --cache "$FORGE_GROWTH_CACHE"
python3 -m unittest discover -s tests -p test_forge_growth.py -v
python3 -m tools.autonomy.forge_growth_replay verify --with-city --cache "$FORGE_GROWTH_CACHE"
python3 -m tools.autonomy.forge_growth_replay apply --cache "$FORGE_GROWTH_CACHE" --operator residual/signal4/01 --value 18
python3 -m pip install --only-binary=:all: --no-deps numpy==2.3.5
python3 -m tools.autonomy.forge_growth_audit tests/fixtures/forge_growth/v1 --data "$FORGE_GROWTH_CACHE"
```

The fetch step retrieves five immutable data files plus a sixth when using --with-city and checks each SHA-256 before saving. To run offline, put the matching files listed in [the fetch manifest](../../tools/autonomy/forge_growth_replay.py) in a single cache directory. The C headers are read as bitmap numbers. They are never compiled. No token, API key, database, or paid model is used. Replay verifies every receipt and both output snapshots, including the independent transfer measurement. The comparative audit is a separate command.

## Roots and experimental boundary

The control base is [0fa6917](https://github.com/Sumuji-zkdwn/primitive-lean/commit/0fa6917fec5a6821d37263d41175fd4e262cb708). Strictly validated parents are [96 Generic operators](https://github.com/Sumuji-zkdwn/primitive-lean/blob/fb252bfd6329caea538c8d66793d028ab3fd3487/docs/autonomy/generic-forge-state.json) and [64 Meta rules](https://github.com/Sumuji-zkdwn/primitive-lean/blob/63ff41847a63afad8c60d4de6aa182aea48e3034/docs/autonomy/meta-forge-state.json). The legacy planners still report SAFETY_BUDGET_REACHED and VERIFIED_RULE_LIMIT. We apply each rule to each compatible seed via both existing rewrite interpreters and deduplicate full output maps. Including the primitive letters and identity, the initial working library has 329 grid and 155 signal maps.

Data come from [Daniel Hepper's basic and extended font8x8 bitmaps](https://github.com/dhepper/font8x8/tree/8e279d2d864e79128e96188a6b9526cfa3fbfef9) and the [Vega Seattle series](https://github.com/vega/vega-datasets/blob/26a83be04c055de257b9807d189a8ee409a14935/data/seattle-weather.csv). Only temperature maxima, minima and wind are used. The 2012–13 training years define the quartile thresholds, 2014 gates admission, and 2015 is measured after the first search. This is an experiment on quantized windows, with no operational weather application.

The 29 probes comprise erasing each site in a 3×3 bitmap or a four-sample stream and advancing a window by one or two positions. Erasure sets a known site to zero. The score counts exact reconstruction of the whole output. Basic glyphs are deduplicated and split by character before extracting patches. Temporal windows stay within their own period. Nearby windows overlap, so row counts are descriptive and do not measure independent trials.

## First expansion

A rule records one two-input Boolean table per output bit. The algorithm learns each entry from the training errors of an ordered pair of parents. Equal counts preserve the first parent's bit. Both a new rule and its resulting operator can enter later proposals. The initial shortlist contains up to twelve distinct training behaviours and the five latest learned parents. If no task in a domain passes, increase the shortlist to 24. Rank proposals on training exact matches, then Hamming errors, reuse, table diversity and deterministic identifiers. Admit at most one per domain per round, requiring a development gain of at least two cases and at least one percentage point over the training-selected parent library. Each probe can sponsor one admission.

All six primitive letters are checked pointwise against both upstream interpreters. Breadth-first expansion of the old grammar up to length eight including the empty word gives 148,550 distinct grid functions and 418 signal functions. A candidate must be outside this union and outside the current library. Each admitted bit-sliced map is evaluated again by an independent scalar interpreter on all 512 or 256 inputs. For signals, the old six letters commute with a two-sample cyclic rotation R. The property is preserved by composition. A single F(R(x)) ≠ R(F(x)) therefore excludes *every* word in those letters regardless of length. This argument concerns the Generic signal alphabet, with no claim about the separate Lean Evolution alphabet.

Six rounds produced twelve maps and ten distinct binary rules. Four of the five references to a newly learned parent change the resulting map when that parent is replaced with identity. The fifth, new/signal4/04, changes zero outputs under that intervention. This ablation does not imply each parent is indispensable to every possible derivation.

[Replay state](../../tests/fixtures/forge_growth/v1/state.json) · [All tasks](../../tests/fixtures/forge_growth/v1/report.json) · [Full benchmark](../../tests/fixtures/forge_growth/v1/audit.json)

| Reference on 29 probes | Wins | Ties | Losses |
| --- | ---: | ---: | ---: |
| Initial working library | 22 | 5 | 2 |
| Best old word selected on training | 21 | 4 | 4 |
| Best old word even with test labels | 21 | 4 | 4 |
| Empirical input lookup with identity fallback | 13 | 0 | 16 |
| Neighbour copy or last-value persistence | 1 | 18 | 10 |
| Highest of the ordinary references per task | 0 | 13 | 16 |

The test oracle and per-task maximum are retrospective diagnostics. They do not select programs. The final library chooses a map by training performance for each task, so its test score can differ from that of the map introduced for the task.

## Second expansion

The first comparison motivated a correction rule. It selects at most four input bits, groups cases by their selected values and learns the most frequent XOR difference between requested and actual output for each group. A correction needs a net training gain of three examples in its group. The objective penalizes extra groups and selector bits. The development gate compares against the first expansion, empirical lookup and simple baseline. The same selection data have been reused, so the original test split is exploratory for this second algorithm.

| Selected application | First layer | Correction | Lookup | Copy or persistence |
| --- | ---: | ---: | ---: | ---: |
| Restore bottom-left pixel, 648 patches | 345 | 475 | 520 | 454 |
| Restore second wind sample, 362 windows | 130 | 140 | 125 | 130 |
| Advance wind window by two, 360 windows | 50 | 44 | 38 | 50 |

Swapping the learned parent of the wind restoration for identity while retaining the same patch rule drops its exact matches from 140 to 90. The two-step wind prediction lost six matches and should be held back. The corrected glyph rule was also applied unchanged to 92 additional glyphs from the same font family after excluding duplicate and basic bitmaps. It obtained 2,494 of 3,312 exact patches against 2,466 for lookup and 2,402 for neighbour copy. This small difference calls for independent replication on other sources. These tests demonstrate no market demand or income.

[Second layer](../../tests/fixtures/forge_growth/v2/operators.json) · [Transfer record](../../tests/fixtures/forge_growth/v2/transfer.json)

## Testing whether the parents matter on real inputs

We tested a frozen Seattle operator on [Vega New York wind data](https://github.com/vega/vega-datasets/blob/26a83be04c055de257b9807d189a8ee409a14935/data/weather.csv). The four wind categories still use the Seattle training thresholds 2.1, 2.9 and 4.0, with strict comparisons. In 2015 the operator recovered the second symbol in 222 of 362 windows. Copying the previous symbol scored 201 and Seattle lookup scored 189. Taking the larger adjacent symbol reached 232. Always inserting the most common New York training category scored 235. The local mode has access to 2012–13 New York labels. These additional comparisons were motivated by inspecting results, so this cohort is now exploratory.

We then let the next generation search all six two-site erasures in New York. The winning proposal fills the last two sites. On 2015 data it improved from 101 to 169 matches against the selected parent pool. A constant pair learned from training reaches exactly 169. Indeed, for **all 16 possible masked inputs**, the proposed function is simply `x | 240`. Replacing either learned parent separately with identity changes 220 or 112 of 256 table entries, but zero of the 16 applicable ones. The proposal is held and contributes no new map to the library.

The probe now checks the distinct inputs seen in train and development before scoring test examples. Its fill reference preserves all bits that never change in training, then sets the other bits to their most frequent joint training value, breaking ties by smallest value. The check holds a candidate if it reproduces that reference on this support, if all its learned parents have zero individual effect there, or if the development gain over the strongest available reference is below two examples or one percentage point. Review status has no automatic effect on admission. A parent can affect a prediction without improving its accuracy.

[Transfer scores, masked inputs and held proposal](../../tests/fixtures/forge_growth/v3/transfer.json)

## Continue on this branch

The replay command restores both layers, including the three experimental corrections, with 336 grid and 163 signal maps. For a fresh application, give the next generation a JSON list with 1–12 tasks. Each task has a unique name, a domain (grid3 or signal4) and train, dev and test arrays with 8–8,192 integer input/output pairs per split. The file must fit in 500,000 bytes. Use disjoint source groups and freeze the split before searching. Bits are packed least-significant site first, as in Generic Forge.

```sh
python3 -m tools.autonomy.forge_growth_replay probe --cache "$FORGE_GROWTH_CACHE" --extra new-probes.json --out candidate.json
```

The probe rebuilds the accepted experimental vocabulary, reuses learned rules and considers one new map per domain. It emits an isolated proposal and test scores. No automatic promotion occurs. For additional first-layer rounds only, use the independent forge_growth grow command with --previous, a higher --rounds value up to 16 and a fresh output directory. Changing the task deck requires a new evaluation cohort.

Keep the existing evidence readable when adding layers. Record negative results and investigate saturation before widening budgets. Independent data, stronger baselines, measured resource costs and evidence of outside use matter more than operator count. No customer records belong in this repository.
