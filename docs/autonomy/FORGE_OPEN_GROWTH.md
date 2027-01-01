# Forge open growth

This draft extends the operator language of Generic Forge and the rule vocabulary of Meta Forge in a separate Python replay. It tests whether a new operation can help on a task the developer did not select as the winner. The task families and selection criteria are still human designed. No Lean receipt, production branch, ledger limit or existing schedule changes here.

## Reproduction

Use Python 3.12 from the repository root. The core uses only the standard library. The optional exhaustive benchmark uses NumPy 2.3.5.

```sh
export FORGE_GROWTH_CACHE="$(mktemp -d)/inputs"
python3 -m tools.autonomy.forge_growth_replay fetch --with-city --with-retro --with-genome --with-digits --with-shared-support --cache "$FORGE_GROWTH_CACHE"
python3 -m unittest discover -s tests -p test_forge_growth.py -v
python3 -m tools.autonomy.forge_growth_replay verify --with-city --with-retro --with-genome --with-eca --with-algorithms --with-digits --with-matching --with-edge-support --with-certified-support --with-lazy-support --with-shared-support --with-incremental-support --with-matching-repair --with-local-support --with-branch-support --with-shift-support --with-assignment-count --with-schema-count --with-injection-count --cache "$FORGE_GROWTH_CACHE"
python3 -m tools.autonomy.forge_growth_replay apply --cache "$FORGE_GROWTH_CACHE" --operator residual/signal4/01 --value 18
python3 -m pip install --only-binary=:all: --no-deps numpy==2.3.5
python3 -m tools.autonomy.forge_growth_audit tests/fixtures/forge_growth/v1 --data "$FORGE_GROWTH_CACHE"
```

The fetch step retrieves five immutable data files, plus New York data with `--with-city`, an independently authored bitmap with `--with-retro`, one versioned NCBI RefSeq with `--with-genome`, the official UCI digit splits with `--with-digits`, and the Project Euler Sudoku snapshot with `--with-shared-support`. It checks every SHA-256 before saving. To run offline, put the matching files listed in [the fetch manifest](../../tools/autonomy/forge_growth_replay.py) in a single cache directory. The C headers are read as bitmap numbers. They are never compiled. The pinned retro PNG is decoded by a bounded standard-library reader; it accepts only the exact 128 x 48, two-bit indexed layout and verifies every chunk CRC. The FASTA parser requires accession NC_045512.2, exactly 29,903 A/C/G/T symbols and a second sequence-only digest. No token, API key, database, paid model or image package is used. Replay verifies every receipt and all output snapshots. The comparative audit is a separate command.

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

## Persistent generation and an independent font

The next probe starts from all 15 two-stage experimental operators and the ten reusable binary rules. Its source is [Thomas Singer's `8x8.png` at commit `632d6bc`](https://github.com/tmssngr/8x8-bitmap-font/blob/632d6bc35d5a9c10055ba13fa0ad8fa427c95bc3/8x8.png), [licensed OFL-1.1](https://github.com/tmssngr/8x8-bitmap-font/blob/632d6bc35d5a9c10055ba13fa0ad8fa427c95bc3/LICENSE.md) and pinned by SHA-256. The 96 source glyphs are exact maps rather than screenshots. Twenty maps equal a glyph already exposed in the two earlier font inputs and are removed. The remaining 76 are frozen by glyph, not patch, into 44 training, 16 development and 16 test glyphs. This produces 11 recovery or shift tasks; overlapping patches within a glyph remain descriptive.

The winning search proposal tried 12,257 parent/rule combinations and restored the first missing pixel. Its learned parent matters on the applicable data: replacing `new/grid3/03` by identity changes 64 of all 512 outputs, including 43 of the 179 train/development inputs, and lowers development accuracy from 379 to 349 of 576. The candidate is also distinct from every inherited full truth table. It nevertheless loses decisively to a free empirical lookup selected on training data, so the generation is sealed with no admission.

| Exact patches | Inherited parent | New candidate | Copy/fixed fill | Empirical lookup |
| --- | ---: | ---: | ---: | ---: |
| Development, 576 | 349 | 379 | 349 | **485** |
| Test, 576 | 353 | 380 | 356 | **492** |

[Sealed generation](../../tests/fixtures/forge_growth/v4/generation.json)

A generation records its source identity, parent digest, complete proposal, test digest, admission list and its own digest. Re-entry independently evaluates the candidate on every domain input, rejects a full-table duplicate, verifies learned-parent ablations and refuses a changed table even if the envelope digest is recomputed. Held candidates are never installed. A reviewed recipe can explicitly admit a candidate and extend both vocabularies. A later probe can replay and inherit a checked generation, including one with an empty admission:

```sh
python3 -m tools.autonomy.forge_growth_replay probe \
  --cache "$FORGE_GROWTH_CACHE" \
  --generation tests/fixtures/forge_growth/v4/generation.json \
  --extra next-independent-probes.json --out candidate.json
```

## Re-entry on a four-symbol genome stream

We re-entered the sealed negative font generation, all 15 two-stage experimental operators and all ten reusable rules on a different kind of source: the versioned NCBI RefSeq [NC_045512.2](https://www.ncbi.nlm.nih.gov/nuccore/NC_045512.2). [NCBI's molecular-data policy](https://www.ncbi.nlm.nih.gov/home/about/policies/) says that NCBI places no restrictions on use or distribution, while warning that original submitters may still assert rights. The repository stores no sequence copy. Fetch uses the official endpoint, pins the response and sequence digests, and records the accession. This is a finite symbol-stream test, not a biological or medical model.

A/C/G/T map to 0/1/2/3. Three non-overlapping 8,195-symbol regions beginning at offsets 0, 10,000 and 20,000 are frozen as training, development and test. The gaps prevent a four-symbol window from crossing a split boundary. The probe tries four erasures and one- and two-step advances. It considered the inherited library and rules in 5,881 parent/rule evaluations. The only development-eligible map predicted a one-step advance. It is globally distinct from every inherited 256-input table. Replacing `p:rotate_left` or `p:reverse` by identity changes 252 or 192 of all inputs, so the proposal is not a syntactic parent reference.

| Exact 4-symbol windows | Inherited parent | New candidate | Empirical input lookup |
| --- | ---: | ---: | ---: |
| Development, 8,191 | 2,088 | 2,420 | **2,651** |
| Test, 8,191 | 2,302 | 2,406 | **2,682** |

The candidate improves the inherited parent by 332 development and 104 test windows, but loses to the training-only lookup by 231 and 276. It is held and changes neither vocabulary. Rows overlap within each region, so these counts are descriptive. This exposed RefSeq is now regression data, not fresh future evidence. The result shows reusable search machinery, not sequence-analysis utility, outside demand or revenue.

[Second sealed generation](../../tests/fixtures/forge_growth/v5/generation.json)

## Generated check on two elementary cellular automata

The next generation re-enters both sealed generations, all 15 two-stage operators and all ten reusable rules. It uses the public finite definitions of elementary cellular automata Rule 30 and Rule 110 rather than downloading another dataset. Each rule runs for 24 steps on a cyclic row of 256 cells. A fixed integer tag is expanded into a distinct 256-bit initial condition for each train, development and test split. Adjacent cells are packed into a four-symbol alphabet and then into cyclic four-symbol windows. The generator, seed expansion, split tags and packing are part of the replay record.

The search evaluated 5,650 parent/rule combinations. Its only development-eligible proposal restores the second symbol using two previously learned operators, `residual/signal4/01` and `new/signal4/03`. It is distinct from every inherited truth table on the full 256-input domain. Replacing the first parent by identity changes 236 domain outputs and 44 of the 64 observed train/development inputs; development accuracy falls from 1,851 to 1,626 of 6,144. Replacing the second changes 112 domain outputs but only four observed inputs; development accuracy falls to 1,841.

The generator also repeats the complete search after removing each selected parent. Without `residual/signal4/01`, the best remaining proposal reaches 1,841 development matches. Without `new/signal4/03`, another full truth table still reaches 1,851. Therefore the first parent has a ten-case search-level contribution, while the second affects the fixed proposal but is not indispensable to the best development score. This distinction is recorded rather than treating a syntactic reference as reusable evidence.

| Exact four-symbol windows | Inherited parent | New candidate | Fixed fill | Empirical lookup |
| --- | ---: | ---: | ---: | ---: |
| Development, 6,144 | 1,529 | 1,851 | 1,841 | **2,095** |
| Test, 6,144 | 1,562 | 1,833 | 1,828 | **2,025** |

The candidate improves the inherited parent by 322 development and 271 test windows, but its five-case test advantage over fixed fill is small and it loses to the training-only lookup by 192. It is therefore held. The generation admits no map or rule and preserves the 336 grid / 163 signal library. Windows overlap within a cellular-automaton row, so the counts are descriptive rather than independent trials. This is a generated finite benchmark, not evidence of a cellular-automaton application, outside demand or revenue.

[Third sealed generation](../../tests/fixtures/forge_growth/v6/generation.json)

## Public finite algorithms and the cost of learning a known formula

The fourth persistent probe re-enters all three preceding generations and compares the inherited
grammar on three exact maps of the integers modulo 256: one Collatz step, binary Gray encoding and
`x -> 5x+1`. The affine permutation `(73*i+19) mod 256` assigns every input exactly once to 96
training, 80 development and 80 test rows. The split was fixed before search. These are generated
formula values, so no copied dataset or uncertain license is involved.

Search considered all three relations together and evaluated 3,920 parent/rule combinations. It
selected the affine map. The proposal improves the inherited parent from 4 to 14 exact development
rows and from 6 to 11 exact test rows. Removing either chosen parent and repeating the complete
search reduces the best development result from 14 to 11, so both parents have a three-row
search-level contribution. This is stronger reuse evidence than fixed-candidate ablation alone.

| Exact affine-map rows | Inherited parent | New candidate | Direct formula |
| --- | ---: | ---: | ---: |
| Training, 96 | 3 | 19 | **96** |
| Development, 80 | 4 | 14 | **80** |
| Test, 80 | 6 | 11 | **80** |

The direct formula needs no fitted examples or stored truth table; the candidate's materialized
8-bit table needs 256 bytes before parent and rule storage. The support screen marks the candidate
`review` because it is genuinely distinct and both parents matter, but the exact one-line baseline
strictly dominates it in accuracy, storage and search cost. The generation therefore admits no map
or rule. It is a reusable negative result: Forge can recombine parents toward an arithmetic relation,
but this representation offers no practical reason to replace the known algorithm. There is no
outside use, demand or revenue evidence.

[Fourth sealed generation](../../tests/fixtures/forge_growth/v7/generation.json)

## Re-entry with full evidence replay and handwriting from separate writers

Explicit `--generation` re-entry now reruns the reviewed recipe for each checkpoint in chain
order. It compares the entire record, including source identity, development gate, parent
interventions, test scores and admission list, before installing anything for that generation.
Review and admission decisions follow repository code. A JSON checkpoint cannot choose its own
recipe or admission policy. The regression test changes an evaluation count and the admission
list, recomputes the envelope digest, and verifies that replay rejects the change without altering
the library. Existing generations reproduce byte-for-byte after canonical serialization.

The fifth persistent probe tests erasure recovery on [UCI Optical Recognition of Handwritten
Digits](https://doi.org/10.24432/C50P49), E. Alpaydin and C. Kaynak (1998), CC BY 4.0. Binarize the
8×8 cell counts at 8, reserve every fifth official training row for development, and keep the
official test writers separate. Exclude exact binary duplicates within and across splits and
against the three earlier bitmap-font inputs. In each split, choose the 192 images with the
smallest SHA-256 values of their binary bitmaps and take all 36 overlapping 3×3 patches. The
repository stores data hashes, aggregate scores, and a derived rule and table. The official
digit classes are unused.

The inherited 15 operators and ten rules enter the search over nine erasure sites. After 8,444
parent/rule evaluations the selected proposal restores the bottom-right pixel. It is distinct
from the existing library and legacy frontier on all 512 possible inputs taken together.
Swapping the learned parent for identity changes 128 outputs across the full domain and
zero of 229 observed inputs. Removing it from the search produces a different full table with
the same development score on the same task. Removing the other parent changes 112 observed
outputs under identity substitution and leaves no qualifying proposal for the same task when
the search is repeated. The whole-deck ablations can select a different missing site, so their
scores describe selection across tasks.

| Exact 3×3 patches | Inherited parent / fixed fill | New candidate | Empirical lookup |
| --- | ---: | ---: | ---: |
| Development, 6,912 | 4,106 | 4,355 | **5,315** |
| Test, 6,912 | 4,083 | 4,363 | **5,225** |

The candidate's 512-entry table takes 1,024 bytes as unsigned 16-bit values, before parent and
rule storage. For this task a direct empirical majority lookup can store 256 prediction bits
for the visible contexts in 32 bytes, with the same zero fallback for unseen contexts. It scores
862 more held-out patches and needs no parent search. The proposal is held. The patch counts
overlap within each image, and the cohort is now exposed. This benchmark supplies no evidence
of outside adoption, demand or revenue.

[Fifth sealed generation](../../tests/fixtures/forge_growth/v8/generation.json)

## Classification by relabeling classes of bipartite graphs

The sixth continuation replays all five earlier checkpoints and tries a different output
representation: one label per 3×3 binary adjacency matrix. The label asks whether the two
sets of three vertices can be paired along existing edges. Enumerating the six permutations and
independently testing the seven nonempty row subsets by [Hall's condition](https://math.mit.edu/~goemans/18433S15/matching-notes.pdf)
agree on all 512 matrices. No external dataset is copied.

Row and column relabelings give 36 graph classes. Split their canonical representatives by
SHA-256 into 18 training, nine development and nine test classes. Each class counts once.
The split is defined before candidate fitting. For each inherited grid map, and for each
inherited grid rule applied to a learned map and identity, Forge takes the minimum and maximum
output bit count over each relabeling class. It learns a majority label per feature pair on
training data and selects by development accuracy. Full 512-input label tables reduce 378
constructions to 62 distinct behaviors. The selected table is distinct from the inherited
operator tables and the exhaustive legacy word frontier through length eight.

| Exact graph classes | Development, 9 | Test, 9 |
| --- | ---: | ---: |
| Inherited feature and rule | 9 | 5 |
| Remove the selected parent and repeat search | 8 | 4 |
| Remove the selected rule and repeat search | 9 | 6 |
| Search with the original vocabulary only | 8 | 4 |
| Training-only lookup | 7 | 4 |
| No isolated vertex | 8 | 9 |
| Exact matching | 9 | 9 |

The map and rule named `new/grid3/01` are separate inputs to the construction.
Removing the map changes 120 of 512 predictions after reselection and costs one development
and one test class. Removing the rule changes 87 outputs but allows a tied alternative with
one more correct test class. This establishes a contribution from the parent on this split
and no accuracy advantage from that particular rule.

The no-isolated-vertex shortcut misses 18 matrices overall. Direct matching handles all
512, requires at most six permutation checks per input, and needs neither training nor a
stored prediction table. The selected 64-byte packed label table remains experiment evidence
only. The small test split is now exposed. No outside use, demand or revenue was verified.

[Sixth sealed generation](../../tests/fixtures/forge_growth/v9/generation.json)

## Transfer from matching classification to assignment edge filtering

The seventh continuation consumes the re-derived 64-byte classifier from the immediately
preceding checkpoint. For each present edge of a 4×4 assignment graph, delete its row and
column and apply the 3×3 classifier to the remaining graph. Keep the edge if the classifier
predicts a perfect matching. With an exact classifier this preserves precisely the edges
that occur in at least one complete assignment, because a matching in the minor extends by
adding the deleted edge. This is the balanced case of
[all-different constraint filtering](https://cdn.aaai.org/AAAI/1994/AAAI94-055.pdf).

The frozen classifier is reused without refitting. The larger inputs and edge-mask target
are new. The minors are in the earlier 3×3 domain, whose evaluation cohort is already
exposed. The 4×4 benchmark enumerates all graphs, including 27,713 without a matching.
An independent exact oracle takes the union of all available permutation masks and
agrees with exact cofactor filtering on all 65,536 inputs. Comparisons count errors
over the 524,288 present edges. All four full-domain output tables are distinct.

| Filter | Exact edge masks / 65,536 | Supported edges deleted | Unsupported edges kept |
| --- | ---: | ---: | ---: |
| Replayed classifier on each minor | 30,574 | 58,368 | 12,288 |
| Remove classifier and keep every edge | 7,444 | 0 | 271,360 |
| Keep edge when its minor has no isolated vertex | 53,284 | 0 | 18,432 |
| Direct permutation enumeration | 65,536 | 0 | 0 |

Removing the learned classifier changes 63,758 output masks. Its contribution includes
both correct pruning and deletion of edges in valid assignments, which disqualifies it as
an all-different filter. Checking for isolated vertices preserves all valid edges and
produces 22,710 more exact masks. The learned method needs up to 16 minor encodings and
table accesses per graph. The exact baseline checks 24 permutation masks without fitted
parameters. These operation counts do not establish a runtime advantage.

The prior classifier travels as verified checkpoint data. Replay re-derives its parent
checkpoint and rejects a changed parent-table digest even when the outer record is
re-digested. This finite study uses generated graphs. Outside adoption, demand and
revenue remain unverified. The new generation holds the filter.

[Seventh sealed generation](../../tests/fixtures/forge_growth/v10/generation.json)

## Certified reuse in 5×5 assignment edge filtering

The eighth continuation makes the held classifier usable as a feature in exact dispatch.
Re-derive its 512 predictions from the inherited operators and rules, and compare its digest
with the classifier used by the preceding edge-support checkpoint. Partition all 512
possible 3×3 minors by edge count, absence of isolated vertices and the classifier's bit.
For each bucket, use the label only when the independent Hall and permutation checks agree
on a single value for every member. Mixed buckets fall back to exact permutation tests.
Removing the classifier merges feature buckets. It reduces coverage from 386 to 377 inputs.
The two partial tables differ on nine inputs, all of which switch from a certified value
to exact fallback. Both completed functions produce the same exact output.

The fresh larger benchmark uses 4,096 distinct generated 5×5 assignment graphs, sampled in
four groups by deterministic SHA-256 thresholds. The probe checks each present edge via a
4×4 cofactor. It branches on a shortest row of that cofactor and calls the 3×3 decision
procedure on the resulting minors. An independent oracle unions the available 5×5 permutation
masks. All four procedures match that oracle on all 4,096 graphs.

| 3×3 decision procedure | Minor calls | Exact fallbacks | 3×3 permutation checks |
| --- | ---: | ---: | ---: |
| Certified parent feature | 32,723 | 5,400 | 20,298 |
| Remove the parent feature and recertify | 32,723 | 5,823 | 21,290 |
| Enumerate permutations on every minor | 32,723 | 32,723 | 100,245 |
| Direct packed exact lookup | 32,723 | **0** | **0** |

The parent saves 423 exact fallbacks relative to the same guard without the classifier.
It costs 64 bytes of classifier payload plus 15 certified buckets and feature extraction.
The exact 3×3 packed lookup costs 64 bytes and one lookup per minor. It also agrees with
the independent 5×5 oracle and is the simpler reference at this size. Counts exclude
feature and minor construction and do not measure runtime. For practical assignment
models, [MiniZinc already exposes the all-different constraint](https://docs.minizinc.dev/en/stable/lib-globals-alldifferent.html).
This generated cohort is now exposed. Replay refuses a changed certificate statistic
even after recomputing the record digest. The checkpoint keeps the method and results
as evidence, with an empty admission list. Adoption, demand and revenue remain unverified.

[Eighth sealed generation](../../tests/fixtures/forge_growth/v11/generation.json)

## Lazy certified dispatch on Sudoku units

The ninth continuation re-derives the inherited classifier and checks both partial table
digests from the preceding checkpoint. A compiler drops parent reads when the cheaper
features already decide a bucket or when neither parent output can decide it. Only one
base key and one parent value survive as a deferred certificate. Across all 512 inputs,
eager and lazy dispatch have the same partial table and 126 fallbacks. Lazy dispatch reads
the parent on 90 inputs instead of 512. Removing the parent changes nine routes from
certified to fallback. The four policies have three distinct partial tables and the same
completed exact table.

The new workload is local candidate filtering for [Sudoku](https://projecteuler.net/problem=96).
The recipe generates 64 completed boards by deterministic backtracking, masks cells at four
clue counts, then derives candidates from the givens. It uses no published puzzle files. It
checks each of the 27 units per board separately. A candidate survives if it belongs to a
complete assignment for that unit. The independent oracle builds the union of feasible
assignments with suffix dynamic programming. All four cofactor variants agree with it on
all 1,728 unit masks and remove 2,994 of 27,171 candidate occurrences.

| Cofactor variant | 3×3 calls | Parent reads | Exact fallbacks | 3×3 permutation checks |
| --- | ---: | ---: | ---: | ---: |
| Eager certified parent | 34,047 | 34,047 | 4,979 | 19,767 |
| Lazy certified parent | 34,047 | 3,939 | 4,979 | 19,767 |
| Parent removed | 34,047 | 0 | 5,731 | 21,692 |
| Packed exact lookup | 34,047 | 0 | 0 | 0 |

Lazy dispatch skips 30,108 parent reads without changing a result or a fallback.
Compared to parent removal it trades 3,939 parent reads for 752 fewer fallbacks and
1,925 fewer permutation checks. These counts exclude common minor construction and
do not establish a speedup. The exact lookup uses the same 64-byte table payload as the
parent, plus no feature buckets. The suffix oracle uses no trained payload and visits
63,573 cached states across the benchmark. These are different work units and cannot
be compared as wall-clock costs. Standard free solvers expose the same constraint
directly, as in the [OR-Tools Sudoku example](https://github.com/google/or-tools/blob/stable/examples/python/sudoku_sat.py).

These boards can have multiple completions and their units share givens. This measures
local filtering on an exposed cohort. Full solving, outside use, demand and revenue
remain unverified. Replay rejects re-digested changes to the dispatch evidence. The
generation records the compiler experiment with an empty admission list.

[Ninth sealed generation](../../tests/fixtures/forge_growth/v12/generation.json)

## Shared cofactor states on published Sudoku boards

The tenth continuation replays the lazy dispatch from the previous checkpoint.
It uses a single exact feasibility cache per Sudoku unit across all forced edges.
Before a lookup it removes unavailable digits from each row and sorts the remaining
row masks, retaining the available digit set in the key. Neither a deleted digit
nor the original row order changes whether a perfect matching exists. The support
calculation still attaches each answer to the original candidate edge.

The held policy was run on the [published Project Euler #96 input](https://projecteuler.net/problem=96).
The pinned file has 50 indexed boards, with the same grid at positions 09 and 41.
After removing that duplicate, all variants agree with the independent suffix-DP
oracle on 1,323 units from 49 boards. They remove 2,742 of 26,226 candidate
occurrences. The exhaustive test also compares the new support calculation with
the union of matching permutation masks on every 4×4 bipartite graph, including
infeasible ones. The published boards are fetched separately and are now exposed
regression data. The record stores their source digest and aggregate results.

| Variant | 3×3 calls | Parent reads | Exact fallbacks | Permutation checks |
| --- | ---: | ---: | ---: | ---: |
| Prior lazy dispatch | 32,662 | 4,488 | 5,547 | 22,383 |
| Shared states, lazy dispatch | 15,924 | 2,314 | 2,809 | 9,288 |
| Shared states, parent removed | 15,924 | 0 | 3,163 | 9,890 |
| Prior packed exact lookup | 32,662 | 0 | 0 | 0 |
| Shared states, packed exact lookup | 15,924 | 0 | 0 | 0 |

Shared states reduce calls to the 3×3 decision procedure by 51.2%. Each shared
variant has 14,495 cache hits and 66,377 misses, with at most 360 entries alive
within one unit. Reusing the parent saves 354 exact fallbacks within the shared
search, at the cost of 2,314 parent reads. Its partial table differs from the
parent-removed route on nine of 512 inputs. Both complete to the same table as
the packed 64-byte exact lookup. The lookup remains the simpler decision procedure,
and the counts do not measure wall-clock speed or total memory. This describes
local unit filtering. Full Sudoku solvers such as the
[OR-Tools CP-SAT example](https://github.com/google/or-tools/blob/stable/examples/python/sudoku_sat.py)
can handle the whole puzzle. Outside use, demand and revenue remain unverified.

Replay verifies the previous dispatch table, refuses a modified input snapshot and
recomputes the checkpoint so that re-digesting a modified result cannot validate it.
The generation records the composition and keeps the admission list empty.

[Tenth sealed generation](../../tests/fixtures/forge_growth/v13/generation.json)

## Reusing exact support after candidate deletion

The eleventh continuation replays the shared cofactor filter and its inherited
classifier, then propagates the exact output across successive candidate deletions.
A matching after deletion was also a matching before deletion. It uses only edges
in the previous support, so intersecting the new input with the previous support
preserves every remaining matching. If the intersection contains the entire old
support, every old matching survives. If a row becomes empty, the result is the
empty support. Otherwise, run the inherited filter on the narrowed graph. The
implementation checks that the input shrinks on the same rows.

The new workload fixes up to five queens on 8×8 and 9×9 boards. Generated walks
choose legal placements by a fixed hash order and never query a solver. Earlier
placements exclude columns and diagonals from later rows. Each snapshot checks
column assignment support given those exclusions. The remaining queens' mutual
diagonals are outside this support calculation. The cohort uses the public
[CSPLib N-Queens specification](https://www.csplib.org/Problems/prob054/) and
contains 125 distinct histories, 745 snapshots and 446 distinct graphs. Of the
distinct graphs, 51 lack even a column assignment. Later snapshots share prefixes
and this generated cohort is now exposed.

| Variant | Solver calls | Candidate edges sent to solver | 3×3 calls | Parent reads | Permutation fallbacks |
| --- | ---: | ---: | ---: | ---: | ---: |
| Shared cofactor, recompute each time | 745 | 25,677 | 5,309 | 297 | 354 |
| Shared cofactor, carry prior support | 693 | 25,162 | 5,252 | 290 | 325 |
| Carry support, remove learned classifier | 693 | 25,162 | 5,252 | 0 | 508 |
| Carry support, packed exact lookup | 693 | 25,162 | 5,252 | 0 | 0 |
| Alternating cycles, recompute each time | 745 | 25,677 | 0 | 0 | 0 |
| Alternating cycles, carry prior support | 693 | 25,162 | 0 | 0 | 0 |

All six output tables agree with the independent suffix-DP oracle at every
snapshot. The learned parent changes nine fallback routes over the exhaustive
512-input minor domain. It avoids 183 fallbacks on this cohort, while the packed
64-byte exact table eliminates all of them. The alternating-cycle baseline
uses one perfect matching and bitset reachability, with zero fitted data.
Carrying support reduces its augmenting-path edge visits from 16,442 to 16,095.
It also saves 52 solver calls with either engine, including 15 unchanged-support
returns and 37 newly empty-row shortcuts. The counts exclude row-intersection
cost and describe work in each algorithm's own units. In the local Python 3.12.16
comparison, median times were 243.1 ms for shared cofactor recomputation, 246.0 ms
with prior support, 243.7 ms with prior support and packed lookup, and 36.5 ms
for alternating cycles with recomputation (38.0 ms with prior support).
The timing used `evaluate` on both prepared cohorts with fresh counters, one
warm-up and seven measured repetitions with rotated solver order. It excludes
cohort generation, dispatch compilation and oracle evaluation. This run showed
no wall-clock gain from carrying support. The matching baseline uses the
balanced case of [all-different filtering](https://cdn.aaai.org/AAAI/1994/AAAI94-055.pdf).

The exhaustive test checks all 19,683 ordered subgraph transitions on 3×3
graphs against permutation enumeration. Replay recomputes the generated cohort,
parent ablations and counters, and rejects a modified counter with a recomputed
digest. The generation admits no duplicate output behavior. A use worth testing
is retaining exact support inside search branches with repeated candidate deletions.
The matching baseline already gains from the same reuse rule. Outside adoption,
demand and revenue remain unverified.

[Eleventh sealed generation](../../tests/fixtures/forge_growth/v14/generation.json)

## Repairing a matching after candidate deletion

The twelfth continuation replays the deletion-only support checkpoint and compares
its cofactor dispatch with a new representation of the assignment state. Keep
both the previous exact support and one perfect matching, represented by its
column owners. After narrowing the candidate masks, retain the matching edges
that survive and start augmenting searches from the unmatched rows. An augmenting
path can change any retained edge. If no path exists from an unmatched row, a
perfect matching is impossible on the narrowed graph. After repair, the same
alternating-cycle pass as in the prior baseline recovers the exact support.
At most one owner per column stays live for a unit path. There is no new fitted
dispatch table.

For [CSPLib #67](https://www.csplib.org/Problems/prob067/), we generate order-6 and
order-8 Latin squares with coordinatewise addition on products of cyclic sets
and independent relabelings of rows, columns and symbols. A fixed ordering
reveals half of each square's clues. Every row and column retains its original
vertices, including fixed cells with singleton domains. The source generator
drops consecutive unchanged states and duplicate complete paths. It never
consults a solver to select clues. All variants agree with the independent
suffix-DP oracle on 3,995 snapshots from 224 unit histories, comprising 3,003
distinct graphs across both sizes. The paths share prefixes and every snapshot
comes from an extendable board. The exposed cohort covers local row and column
filtering, without full board search or backtracking. The exhaustive transition
test also covers infeasible graphs and checks all 19,683 ordered 3×3 subgraph
pairs against permutation enumeration.

| Variant | Solver calls | Augmenting-path edge visits | 3×3 calls | Learned reads | Permutation fallbacks |
| --- | ---: | ---: | ---: | ---: | ---: |
| Alternating cycles from scratch | 3,995 | 87,024 | — | — | — |
| Carry exact support, rebuild matching | 3,905 | 85,908 | — | — | — |
| Carry exact support and repair matching | 3,905 | 10,932 | — | — | — |
| Carry exact support, inherited cofactor dispatch | 3,905 | — | 28,730 | 1,148 | 1,040 |
| Carry exact support, classifier removed | 3,905 | — | 28,730 | 0 | 1,711 |
| Carry exact support, packed exact 3×3 lookup | 3,905 | — | 28,730 | 0 | 0 |

Witness repair cuts augmenting-search edge visits by 87.3% compared with carrying
support alone. Both do 216,012 reachability checks. Local Python 3.12.16 median
times for the first three rows were 159.39, 165.08, and 122.02 ms. Timing used
the two prebuilt cohorts, fresh counters, one warm-up and nine measurements
with rotated order. Times exclude input construction and the oracle. Import
`latin_histories` and `evaluate` from
[the repair experiment](../../tools/autonomy/forge_growth_matching_repair.py)
to repeat the timing, passing a fresh `Counter()` over both sizes per repetition.
The learned route saves 671 fallbacks at the cost of 1,148 table reads. The
64-byte packed exact lookup already avoids every fallback on this minor domain.

Replay rebuilds the witnesses, verifies the classifier across all 512 minor
inputs, and rejects an edited retained-edge counter even with a recomputed digest.
All six methods produce one output behavior and the generation admits no
duplicate operator. [MiniZinc provides a Latin-square model](https://docs.minizinc.dev/en/stable/sat.html#modelling-disequality)
that can solve the complete constraint problem.
[Lagerkvist and Schulte document incremental matching in Gecode](https://www.gecode.dev/papers/LagerkvistSchulte_CP_2007.pdf#page=12).
This comparison measures Forge's local propagation against its own baselines.
No runtime comparison with Gecode or MiniZinc was run. Outside adoption,
demand and revenue remain unverified.

[Twelfth sealed generation](../../tests/fixtures/forge_growth/v15/generation.json)

## Limiting cycle filtering to changed support components

The thirteenth continuation replays the Latin-square witness repair and uses it
for a weekly assignment in [CSPLib #26](https://www.csplib.org/Problems/prob026/).
A round-robin rotation fixes weekly pairings for 12 or 16 teams. Previous weeks
receive legal slot permutations in a fixed hash order, up to 16 attempts per
week. A pair loses a slot for its target week when either team has already used
it twice. A history ends when the generator cannot extend the partial schedule
within this budget or reaches the target week. The generator runs independently
of every matching algorithm. It drops repeat graphs within a path and duplicate
paths of candidate masks. No example schedule or solver code is imported.

The candidate first narrows the graph by the previous exact support and repairs
the old matching. If the graph stays feasible, it recomputes alternating-cycle
support only inside old support components touched by a supported-edge deletion.
A component is connected by old supported edges in the original bipartite
graph. Every surviving perfect matching is a union of assignments inside those
old components. In an unchanged component, any old supported edge can still
be chosen: use its old matching restricted to the component and keep the
repaired matching everywhere else. If repair fails anywhere, the whole support
is empty. The test covers all 19,683 ordered 3×3 deletion transitions against
permutation enumeration, including infeasibility.

All six variants agree with an independent suffix-DP oracle on 4,376
snapshots from 873 histories and 3,256 distinct graphs. Two distinct graphs
have no weekly assignment. Snapshots share prefixes and the cohort is now
exposed. The benchmark checks one week's feasible slots given the preceding
weeks. It does not solve a whole tournament.

| Variant | Augmenting edge visits | Reachability checks | Learned reads | Permutation fallbacks |
| --- | ---: | ---: | ---: | ---: |
| Alternating cycles from scratch | 123,463 | 234,940 | — | — |
| Repaired witness, full cycles | 35,200 | 234,940 | — | — |
| Repaired witness, affected components | 35,200 | 234,902 | — | — |
| Shared cofactor with inherited dispatch | — | — | 691 | 728 |
| Shared cofactor with classifier removed | — | — | 0 | 811 |
| Shared cofactor with packed exact lookup | — | — | 0 | 0 |

Replaying the previous repair reduces augmenting edge visits by 71.5% on this
cohort. Component screening finds only four rows to reuse, all in 12-team
histories. Python 3.12.16 medians for the first three rows were 291.35,
230.74 and 240.11 ms. Each variant ran both prepared cohorts with fresh
counters, one warm-up and nine measured repetitions in rotated order.
Input construction and oracle evaluation were outside the timed interval.
The extra component scan made the measured run 4.1% slower than full
cycle filtering with repair. The repair holds one witness with one owner per
slot. The screened variant additionally builds a list of active rows and a
map of pending rows for each cycle pass with prior support.

The inherited classifier avoids 83 fallbacks with 691 reads. The packed
64-byte exact lookup avoids all of them. Replay re-derives the classifier
from the inherited vocabulary, compares all 512 minor routes and rejects
an edited reuse counter even with a recomputed digest. All six methods
have one output behavior on the workload, so the admission list stays empty.
[Existing constraint propagation work](https://sites.cs.st-andrews.ac.uk/people/ipg1/papers/gac-alldifferent.pdf#page=2)
evaluates component-based filtering in full search, and
[CSPLib offers runnable full-tournament models](https://www.csplib.org/Problems/prob026/models/).
This run measured no full-solver comparison, outside adoption, demand or revenue.

[Thirteenth sealed generation](../../tests/fixtures/forge_growth/v16/generation.json)

## Restoring assignment state between search siblings

The fourteenth continuation replays the tournament generation and reuses its
affected-component filter on a branching workload. A search node now returns
an immutable triple of input domains, exact support and a matching witness.
Depth-first traversal passes the same parent triple to each child. Both child
graphs are subgraphs of the parent, so the parent's exact support and retained
witness edges are valid inputs to repair on either branch. A failed child can
erase its own witness without affecting its siblings. The previous path
runner uses the same transition function. A focused test checks a failed
child followed by a feasible sibling whose graph is larger in one row.

The workload projects the public [CSPLib #7 all-interval
specification](https://www.csplib.org/Problems/prob007/) onto the all-different
constraint for adjacent absolute differences. For sizes 7 and 8, it fixes
the first two values and the last two values in that order, enumerating all
choices without replacement. It builds each difference domain from the
Cartesian product of the two endpoint domains and drops zero. Fixing a value
only removes endpoint choices, so every parent-to-child graph transition
deletes edges. The tree visits all branches to depth four, including
infeasible assignments, without consulting a solver. This independently
generated cohort uses no imported instance or model files and is now exposed. CSPLib publishes
the specification under CC BY 4.0.
Matching support for the difference domains is a relaxation of the full
sequence problem, since adjacent differences share sequence variables.

An independent suffix-DP oracle agrees with all eight methods at all 3,181
nodes, covering 1,496 distinct graphs, including 970 infeasible graphs.
Depth-first repair returns to a parent state before 2,518 sibling visits and
holds at most five assignment checkpoint slots per tree. The exact-input
memoization baseline has 1,685 hits and stores up to 964 entries in one tree.
These counts exclude the prebuilt tree, the output list and Python object
overhead.

| Variant | Solver calls | Augmenting edge visits | Reachability checks | Median ms |
| --- | ---: | ---: | ---: | ---: |
| Alternating cycles from scratch | 3,181 | 56,574 | 49,853 | 86.50 |
| Alternating cycles with exact-input memoization | 1,496 | 26,615 | 23,876 | 42.69 |
| Restore exact support, rebuild witness | 1,299 | 21,358 | 49,853 | 66.66 |
| Restore support and repair witness, full cycles | 1,299 | 6,209 | 49,853 | 56.24 |
| Restore support and repair witness, affected components | 1,299 | 6,209 | 32,953 | 53.74 |

The times are from the [experiment module](../../tools/autonomy/forge_growth_branch_support.py)
on Python 3.12.16. Each repetition traverses both prebuilt trees with fresh
counters for the pair. The median uses nine measured repetitions after one warm-up,
with rotated method order. Input construction and the oracle are outside the
timed interval. Restoring the witness cuts augmenting edge visits by 70.9%
against restoring support alone. The inherited component scan cuts
reachability checks by 33.9% against full cycles with repair. Exact-input
memoization is faster on this cohort of repeated graphs and retains more
entries. The local path is worth evaluating where repeated subgraphs are
scarcer and retaining every result would be costly.

In the cofactor comparisons, the learned dispatch makes 1,026 parent reads
and falls back 820 times. Removing the learned parent increases fallbacks to
1,492. The 64-byte packed lookup has zero fallbacks. Replay verifies all 512
minor inputs, recomputes branch evidence and rejects a changed sibling count
with a recomputed digest. The eight completed output tables agree throughout
the cohort, so the generation admits no operator. CSPLib supplies
[complete MiniZinc and Gecode models](https://www.csplib.org/Problems/prob007/models/).
[Copying and recomputation during backtracking](https://www.gecode.org/papers/ReischukSchulteEa_CP_2009.pdf#page=6)
are established solver techniques. Full-solver performance, adoption, demand
and revenue remain unverified.

[Fourteenth sealed generation](../../tests/fixtures/forge_growth/v17/generation.json)

## Restoring assignment state with spare workers

The fifteenth continuation reuses the branch traversal, the retained
matching and the affected-component filter on rectangular assignments.
A checkpoint stores one owner per candidate column, including unowned
columns. For a new edge from row \(u\) to a column owned by \(v\), the old
matching can be changed along an alternating cycle returning to \(u\), or
along a path from \(v\) to an unowned column. An edge to an unowned column
can be taken directly. The matcher follows these paths through a single
terminal bit. The symmetric difference with any other row-saturating
matching decomposes into alternating cycles and paths between columns.
This gives the converse. Components of the old support share no columns,
so the prior proof for reusing unaffected components also applies here.
The tests enumerate all injections on 64 graphs of size 2×3 and 4,096 of
size 3×4, and check all 729 edge-deletion transitions at size 2×3.

[AtCoder's shift-assignment
problem](https://atcoder.jp/contests/awc0013/tasks/awc0013_e) motivates a
different output: for each shift, return every worker who can take that
shift while all shifts remain staffed. The experiment constructs 16
synthetic availability matrices at each of 6×9 and 8×12. A fixed hash of
scenario, shift and worker sets each edge at density 3/8 or 5/8 according
to scenario parity. Each tree enumerates zero, one or two worker absences.
Its shapes and support tables are sealed in v18. It incorporates no
contest instances, worker data or model code. This benchmark records
infeasibility when full coverage fails. AtCoder's original task maximizes
coverage and can return a partial assignment in that case.

All six methods agree with suffix dynamic programming at all 2,000 nodes,
covering 1,934 distinct graphs and 137 distinct infeasible graphs.
Replaying the previous witness cuts augmenting edge visits by 83.1%
against reusing support alone. Local filtering cuts reachability checks by
5.7% against the same witness repair with full reachability. Each
depth-first variant keeps at most three checkpoints per tree. The
rectangular variant stores only the real rows plus the worker-owner
array, while padding adds three or four dummy rows to both domain and
support arrays. The memoized baseline has 66 exact-input hits and stores
up to 79 entries in one tree. These counts exclude tree inputs, result
lists and Python object overhead.

| Variant | Augmenting edge visits | Reachability checks | Median ms |
| --- | ---: | ---: | ---: |
| Direct filtering from scratch | 38,552 | 100,228 | 121.15 |
| Direct filtering with exact-input memoization | 37,440 | 97,088 | 118.60 |
| Restore prior support, rebuild matching | 36,120 | 98,264 | 125.45 |
| Restore support and repair matching, all rows | 6,099 | 98,264 | 98.76 |
| Restore support and repair matching, affected components | 6,099 | 92,665 | 102.40 |
| Pad to square, restore matching and filter affected components | 16,441 | 212,071 | 195.08 |

Python 3.12.16 timings used one CPU, one warm-up, and nine measured
repetitions in rotated method order. Each repetition traversed both
prebuilt cohorts with fresh counters. Generation and oracle work were
outside the timed loop. The affected-component scan was 3.7% slower than
repair with full reachability despite reducing reachability checks.

A separate free-library comparison used
[SciPy's rectangular assignment solver](https://docs.scipy.org/doc/scipy/reference/generated/scipy.optimize.linear_sum_assignment.html)
(version 1.17.0). It used a 0/1 cost matrix with cost one for disallowed
edges. A nonzero minimum made the schedule infeasible; for each permitted
edge of a feasible schedule, the solver deleted that row and column and
kept the edge exactly when the residual minimum was zero. This independent
forced-edge baseline agrees at all 2,000 nodes and took 893.22 ms under
the same timing protocol, including cost-matrix construction. The time
compares these support-extraction implementations on this cohort.
[Matching-based all-different filtering](https://cdn.aaai.org/AAAI/1994/AAAI94-055.pdf)
is established; the experiment measures the transfer of Forge's state
across these synthetic absence branches.

Run the six comparisons directly with
`python -c 'from tools.autonomy.forge_growth_shift_support import experiment; print(experiment())'`.
The full replay checks the prior generation before recomputing the v18
receipt and rejects a changed reuse counter even with a recomputed digest.
The six output tables are identical over the complete cohort, so v18
adds no operator to the finite library. The square 3×3 classifier is
outside the rectangular path. This now-exposed synthetic cohort measures
availability filtering under absences. It supplies no evidence of
deployment, actual demand or revenue.

[Fifteenth sealed generation](../../tests/fixtures/forge_growth/v18/generation.json)

## Counting complete assignments across deletions

The sixteenth continuation reuses exact branch support to count every
perfect assignment. [AtCoder O - Matching](https://atcoder.jp/contests/dp/tasks/dp_o?lang=en)
asks for this count modulo a prime on one compatibility matrix. Here the
answer is an exact integer at every node of a deletion tree. This supports
asking how many complete assignments survive alternative restrictions.

An edge outside the exact support occurs in no perfect matching, so pruning
it leaves the count unchanged. The remaining bipartite components contribute
independent factors. A component with different numbers of rows and columns
rules out a perfect matching. A balanced component contributes a count
computed by subset dynamic programming, visiting rows in ascending order of
candidate count. The peak counts below measure cached subset states, excluding
the assignment checkpoints, inputs, interpreter overhead and output lists.

The independent reference evaluates Ryser's inclusion-exclusion formula,
which sums over subsets of columns and uses no retained matching state.
All four methods agree at all 336 distinct graphs in the generated cohorts.
For size 10 and size 12, each family has eight compatibility matrices
generated from fixed hashes. Each matrix seeds a tree with two
single-edge-deletion children per interior node, to depth two. The three
families are two isolated blocks, the same topology of blocks with edges in
one direction between them, and unstructured hash-generated edges.
Cross-block edges in the one-way family cannot appear in a perfect matching
because the other block cannot send any rows back. This family tests whether
support filtering exposes a split concealed by the raw graph. Each family
was fixed before scoring. All 336 graphs are feasible. Separately, exhaust
all 512 square graphs of size 3 against direct enumeration of the six
permutations, including 265 infeasible graphs. The four public contest
samples also agree after taking the modulus. No sample matrices are stored
in this repository.

| Family | Direct subset DP | Raw graph components | Cold exact support | Retained exact support |
| --- | ---: | ---: | ---: | ---: |
| Two isolated blocks | 47.14 ms | 7.25 ms | 14.87 ms | 14.05 ms |
| One-way edges between blocks | 6.35 ms | 6.77 ms | 19.17 ms | 12.15 ms |
| Unstructured | 187.87 ms | 190.45 ms | 199.06 ms | 197.06 ms |

Python 3.12.16, one warm-up and nine timed repetitions in rotated method
order. Each cell is the median for both prebuilt sizes in its family.
Timing includes support and count computation. Tree construction and the
independent reference are outside the timed interval. Retaining support and
witnesses cuts augmenting edge visits from 15,701 to 2,451 compared with
rebuilding them. In the one-way family at size 12, exact support cuts peak
subset states from 122 to 63 against raw component factoring. Support
filtering still loses to direct subset DP in elapsed time on that family.
Raw component factoring wins on isolated blocks. The unstructured
cohort shows no elapsed-time or peak-state advantage for retaining support
over direct subset DP. The timings are descriptive for these inputs.

Run the deterministic comparison from the repository root with
`python -c 'from tools.autonomy.forge_growth_assignment_count import experiment; print(experiment())'`.
Full replay first verifies v18, rebuilds all four count lists and rejects a
changed output-table digest even with a recomputed receipt digest. The four
count lists coincide over every cohort, so v19 adds no primitive map to the
finite vocabulary. The generated and public sample inputs are now exposed.
Contest correctness and this resource comparison provide no evidence of
deployment, demand or revenue.

[Sixteenth sealed generation](../../tests/fixtures/forge_growth/v19/generation.json)

## Reusing assignment counts across schema observations

The seventeenth continuation carries both the v19 matching state and the
count of each connected component down an observation tree. The current
component reuses a factor only when its sorted tuple of row masks, with the
original column labels, equals a key in the immediate parent's state.
This equality gives the same bipartite graph up to row order and therefore
the same permanent. Each current component contributes one factor to the
product. Children build their own factor maps, so both siblings can read
the same parent after a conflict. At depth \(d\), the active path retains
at most \(dn\) row masks across factor keys, in addition to matching
checkpoints, integer counts and Python containers. The exponential subset
cache is still local to a single component evaluation.

[Advent of Code Day 16](https://adventofcode.com/2020/day/16) motivates
counting how many assignments of field names to columns survive observations.
The generated data contain two intervals per field, 8 or 12 fields, eight
schemas per size and family, and one anchor record per schema. The
separate family takes anchor values from two disjoint bands and varies one
column per branch. The overlapping family starts in a common band and
varies three columns per branch. Each depth-three binary tree also has a
root child that forces two columns to take the same field. Every
individual value in that child satisfies some field rule. Each node
intersects the new record's compatible fields with the preceding domains.
No puzzle text, input or outside records are stored in the receipt.

Four methods agree with independent Ryser inclusion-exclusion on all 512
snapshots. Within-cohort deduplication leaves 298 graphs across the four
cohorts, including 30 infeasible graphs. The generated observations are now
exposed. A permutation test checks all 19,683 parent-to-child deletion
transitions on 3×3 graphs. Replay rejects a changed factor-hit counter even
after its receipt digest is recomputed.

| Method | Subset DP states | Parent factor hits | Separate median ms | Overlapping median ms |
| --- | ---: | ---: | ---: | ---: |
| Direct subset DP | 589,813 | 0 | 85.16 | 385.60 |
| Reuse factors on raw domains | 361,169 | 431 | 3.42 | 310.32 |
| Retain exact support, recompute every factor | 458,412 | 0 | 16.24 | 400.95 |
| Retain exact support and reuse parent factors | 360,895 | 458 | 8.50 | 323.25 |

Python 3.12.16, one warm-up and nine measured repetitions in rotated
method order. Each family timing covers both sizes and includes support
and count computation where applicable. Tree generation and the oracle
are outside the timed interval. With exact support held fixed, removing
factor reuse increases subset states by 97,517. With factor reuse held
fixed, raw domains win in elapsed time in each family. The overlapping
12-field cohort still visits up to 4,096 subset states for a single
component. The four methods produce one distinct output table over the
complete workload, so the generation has an empty admission list.

Run the schema comparison directly with
`python -c 'from tools.autonomy.forge_growth_schema_count import experiment; print(experiment())'`.
The experiment tests exact ambiguity counting on synthetic data. Outside
use, demand and revenue remain unverified.

[Seventeenth sealed generation](../../tests/fixtures/forge_growth/v20/generation.json)

## Counting assignments with spare candidates

The eighteenth continuation combines the square component-factor cache
from v20 with the rectangular support and matching checkpoint from v18.
Each row chooses a different column, and unused columns are allowed. This
lets a branch report how many complete assignments survive a new
compatibility observation. Components with fewer columns than rows give
zero. Components with surplus columns each contribute the count of
row-saturating injections. Since components share no columns, their
counts multiply. Exact support preserves every injection. The parent
cache uses the same sorted row masks with original column labels, so
equal keys identify the same local counting problem even when rows move.
Only matching checkpoints and component counts travel down the tree.
Subset states are local to one solve.

Two public examples motivated the evaluation. The ingredient candidates
in [Advent of Code 2020 Day 21](https://adventofcode.com/2020/day/21)
are intersected with each positive observation. Across the four lines
of the public sample, three labels and seven candidates yield exact
counts of 210, 60, 15, 5 and 1, including the unconstrained root. The
[OR-Tools assignment example](https://developers.google.com/optimization/assignment/linear_assignment)
finds one minimum-cost assignment. Keeping its first three tasks and
four workers and imposing per-edge cost ceilings of 110, 95, 90, 75 and
55 gives 18, 14, 6, 0 and 0 feasible assignments. Both public checks
agreed with direct enumeration of injections. No sample records or
outside solver code are included in the receipt.

The main benchmark uses independent synthetic observations. Eight
scenarios each at 6×9 and 8×12 start from either two disjoint pools or a
shared pool. Each depth-three binary tree branches on one candidate's
absence or a row-specific compatibility restriction. All four Forge
methods agree with independent column DP on every one of 480 snapshots.
Within-cohort deduplication leaves 436 graphs, including 70 infeasible
graphs. Direct enumeration checks all 64 graphs of size 2×3 and all
4,096 of size 3×4, plus all 729 deletion transitions at size 2×3.

| Method | Separate subset states | Shared subset states | Separate median ms | Shared median ms |
| --- | ---: | ---: | ---: | ---: |
| Direct subset DP | 18,855 | 192,819 | 17.11 | 240.10 |
| Reuse factors on raw domains | 3,488 | 182,854 | 5.05 | 253.92 |
| Keep exact support, recompute factors | 7,498 | 194,245 | 18.34 | 285.17 |
| Keep exact support and reuse factors | 3,481 | 182,654 | 12.88 | 296.73 |
| Independent column DP | — | — | 40.06 | 89.26 |

Python 3.12.16, one warm-up and nine repeats in rotated method order.
Each median covers both dimensions of one family. Time includes the
solver and output counts, with tree generation outside the timed
interval. The column DP visits candidates one at a time and stores
counts by the subset of rows already covered. Holding support fixed,
removing parent factors raises subset states from 186,135 to 201,743.
With parent factors enabled, the exact-support path takes longer than
raw factoring in both families. In the shared pool, column DP has the
lowest median. Counts measure feasible alternatives and assign no
likelihood to any individual alternative.

Run the deterministic comparison with
`python -c 'from tools.autonomy.forge_growth_injection_count import experiment; print(experiment())'`.
Full replay verifies v20 before recomputing v21 and rejects a changed
factor-hit counter even after its receipt digest is recomputed. Each
cohort has one distinct output table across the four methods, so the
receipt admits zero new finite operators. These synthetic and public
inputs are now exposed. The experiments measure applicability to
small compatibility audits. Deployment, demand and revenue are
unverified.

[Eighteenth sealed generation](../../tests/fixtures/forge_growth/v21/generation.json)

## Counting through interchangeable candidates

The nineteenth continuation reuses the rectangular matching checkpoint
and parent component factors from v21. Inside a component, columns
with identical eligible rows form a class. The subset state becomes a
mixed-radix vector of used counts per class. Choosing a class with
capacity `c` and `u` used columns contributes `c-u` labeled choices
with identical remaining counts. Multiplying by that factor preserves
the count of assignments of distinct candidates. Components whose
columns are all distinct use the original subset search.

Independent synthetic observations cover two disjoint candidate pools
with repeated or independently generated compatibility columns, and a
shared pool with repeated columns. Both dimensions (6×12 and 8×12)
use eight independent depth-three deletion trees per family. Every one
of 720 snapshots agrees with independent column DP. Deduplication within
cohorts leaves 639 graphs, including 14 infeasible graphs. Direct
permutation enumeration checks all 64 graphs at 2×3, all 4,096 graphs
at 3×4, and all 729 deletion transitions at 2×3.

| Candidate pools | v21 states | Grouped with parent factors | Grouped without parent factors | v21 ms | Grouped with parent ms | Grouped without parent ms | Column DP ms |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Separate with repeated columns | 5,170 | 2,196 | 4,833 | 19.84 | 18.30 | 23.42 | 59.96 |
| Separate with individual columns | 5,340 | 3,205 | 7,746 | 16.97 | 17.87 | 25.16 | 54.24 |
| Shared with repeated columns | 361,342 | 110,180 | 114,493 | 574.37 | 177.05 | 191.03 | 118.59 |

Python 3.12.16, one warm-up and nine repeats in rotated method order.
Medians cover both dimensions and include solver setup and counting.
State counts sum cache misses across all component solves. Removing
parent factors keeps matching support fixed and increases the total
from 115,581 to 127,072 states. Grouping is slower with individual
compatibilities despite visiting fewer states. Column DP is fastest
on the shared cohort. On the already exposed v21 shared cohort, all
240 counts also agree, with medians of 310.56 ms for v21, 296.32 ms
for grouped with parent factors and 86.28 ms for column DP. The
speedup on the new shared cohort depends on repeated compatibilities.

Two public checks exercise different readings of the count.
In [CSES School Dance](https://cses.fi/problemset/task/1696), transpose
the public example to cover the smaller side. Exact enumeration gives
two maximum assignments. Removing one of the two interchangeable
candidates gives one, and then removing the sole edge of the other
required row gives zero. For nested row neighborhoods of a
[Ferrers rook board](https://users.math.msu.edu/users/bsagan/Slides/rooks.pdf#page=16),
the full placement count is the product of the available choices in
increasing row-width order. Widths (3, 3, 6, 6, 9, 9), (2, 2, 5, 5, 9, 9)
and (1, 1, 5, 5, 9, 9) give 1,440, 240 and zero by both the product
and the solver. The product is cheaper when nesting is known.

Run the deterministic benchmark with
`python -c 'from tools.autonomy.forge_growth_grouped_count import experiment; print(experiment())'`.
Replay recomputes the preceding checkpoints and rejects a changed
column-merge counter even after the receipt digest is recomputed.
The compared methods produce one distinct output table per cohort
and admit zero finite operators. These inputs are exposed for regression.
The count could support small allocation audits that need to distinguish
an arbitrary feasible choice from a unique one. Outside use, demand
and revenue remain unverified.

[Nineteenth sealed generation](../../tests/fixtures/forge_growth/v22/generation.json)

## Grouping candidates by their remaining compatibilities

The twentieth continuation reuses v22's column neighborhoods and the
retained matching and component factors. Each state counts the unused
labeled candidates in each class, now defined by compatibility with
the remaining rows. Once a row has been assigned, remove its bit from
every signature, sum the counts of newly identical classes, and
discard candidates with no remaining compatible row.

For any two partial assignments with the same remaining counts, a
bijection within each class matches the possible next choices and
completions. A class with `u` unused candidates contributes `u` labeled
choices when eligible for the current row. Those choices all lead to
the same projected state, so the forward DP adds `u` times the
incoming count to that state. This also covers rectangular boards:
unused candidates after the last row require no assignment.

Independent deterministic deletion trees cover 6×12 and 8×12 boards
with separate pools, a shared pool, or a shared pool where three
scarcer rows distinguish candidates that may agree later. All 720
snapshots match the independent column DP. Deduplication by exact row
masks within cohorts leaves 638 graphs, including 19 infeasible graphs.
The direct permutations tests cover all 64 graphs at 2×3 and all 4,096
at 3×4, and also check the retained path on all 729 deletions at 2×3.

| Candidate pools | v22 states | Remaining-row states with factors | Remaining-row states without factors | v22 ms | Remaining-row ms with factors | Remaining-row ms without factors | Column DP ms |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Separate | 3,223 | 1,403 | 3,140 | 24.63 | 27.62 | 36.02 | 63.02 |
| Shared | 216,119 | 27,332 | 29,979 | 272.62 | 99.05 | 104.37 | 97.06 |
| Shared with late merges | 204,194 | 6,516 | 6,941 | 430.68 | 46.66 | 50.66 | 131.99 |

Python 3.12.16, one warm-up and nine repeats in rotated method order.
Medians cover both board sizes in each family. Time includes
counting and traversal, with tree generation outside the timed
interval. State totals count v22 cache misses and distinct forward
states at each depth, respectively. The peak forward-state counter
measures one frontier and excludes the next frontier under construction.
Removing inherited factors while preserving matching checkpoints raises
the new total from 35,251 to 40,060 states. The new representation is
slower than v22 on separate pools, and ordinary column DP is slightly
faster on the shared pool. The strongest gain appears when candidates
become interchangeable after the scarcer rows are assigned.

Two public checks probe applications with different input semantics.
For [AtCoder O - Matching](https://atcoder.jp/contests/dp/tasks/dp_o?lang=en),
samples 1–3 give 3, 1 and 0 exact matchings. For the 5×5 example in
[Project Euler 345](https://projecteuler.net/problem=345), keep only
entries at or above a suitability threshold. Thresholds 100, 200,
300, 350 and 400 leave 46, 21, 14, 3 and 2 complete assignments.
Direct permutations and column DP agree in both checks. The first
checks an exact count against the published small modular answers.
The second illustrates measuring how a minimum suitability rule
affects choice in a scored allocation. The repository records the
derived counts and source links.

Run the deterministic comparison with
`python -c 'from tools.autonomy.forge_growth_suffix_count import experiment; print(experiment())'`.
Replay verifies v22 before recomputing v23 and rejects a changed
suffix-merge counter even after the receipt digest is recomputed.
Each cohort has one distinct count table across all solvers and admits
zero finite operators. The synthetic seeds and public examples are
exposed regression inputs. External use, demand and revenue are
unverified.

[Twentieth sealed generation](../../tests/fixtures/forge_growth/v23/generation.json)

## Continue on this branch

The replay command restores both layers, including the three experimental corrections, with 336 grid and 163 signal maps. The twenty sealed follow-up generations admit nothing, so those counts do not increase. For a fresh application, give the next generation a JSON list with 1–12 tasks. Each task has a unique name, a domain (grid3 or signal4) and train, dev and test arrays with 8–8,192 integer input/output pairs per split. The file must fit in 500,000 bytes. Use disjoint source groups and freeze the split before searching. Bits are packed least-significant site first, as in Generic Forge.

```sh
python3 -m tools.autonomy.forge_growth_replay probe \
  --cache "$FORGE_GROWTH_CACHE" \
  --generation tests/fixtures/forge_growth/v4/generation.json \
  --generation tests/fixtures/forge_growth/v5/generation.json \
  --generation tests/fixtures/forge_growth/v6/generation.json \
  --generation tests/fixtures/forge_growth/v7/generation.json \
  --generation tests/fixtures/forge_growth/v8/generation.json \
  --generation tests/fixtures/forge_growth/v9/generation.json \
  --generation tests/fixtures/forge_growth/v10/generation.json \
  --generation tests/fixtures/forge_growth/v11/generation.json \
  --generation tests/fixtures/forge_growth/v12/generation.json \
  --generation tests/fixtures/forge_growth/v13/generation.json \
  --generation tests/fixtures/forge_growth/v14/generation.json \
  --generation tests/fixtures/forge_growth/v15/generation.json \
  --generation tests/fixtures/forge_growth/v16/generation.json \
  --generation tests/fixtures/forge_growth/v17/generation.json \
  --generation tests/fixtures/forge_growth/v18/generation.json \
  --generation tests/fixtures/forge_growth/v19/generation.json \
  --generation tests/fixtures/forge_growth/v20/generation.json \
  --generation tests/fixtures/forge_growth/v21/generation.json \
  --generation tests/fixtures/forge_growth/v22/generation.json \
  --generation tests/fixtures/forge_growth/v23/generation.json \
  --extra new-probes.json --out candidate.json
```

The probe rebuilds the accepted experimental vocabulary, reuses learned rules and considers one new map per domain. It emits an isolated proposal and test scores. No automatic promotion occurs. The font, genome, cellular-automaton, finite-algorithm, digit, matching, both edge-filtering, Sudoku, N-queens, Latin-square, tournament, all-interval, shift-absence, assignment-count, schema-count, injection-count, grouped-count and suffix-count cohorts are exposed regression data. For additional first-layer rounds only, use the independent forge_growth grow command with --previous, a higher --rounds value up to 16 and a fresh output directory. Changing the task deck requires a new evaluation cohort.

Keep the existing evidence readable when adding layers. Record negative results and investigate saturation before widening budgets. Independent data, stronger baselines, measured resource costs and evidence of outside use matter more than operator count. No customer records belong in this repository.
