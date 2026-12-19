# Persistent Forge Lean Evolution

This is a bounded autonomous extension of the already merged PR #267
(merge commit 50249d37cb1d0d99a8c4e042a9d682b5382c002b). It separates
three responsibilities that were previously missing.

## 1. Persistent certified history

The workflow reads the existing Semantic Foundry data-only ledger and the
new isolated branch `autonomy/forge-lean-evolution-state`, file
`docs/autonomy/forge-lean-evolution-state.json`. It reconstructs the exact
two #267 seed discoveries from the retained actual semantic receipt, then
reruns the four original Lean certificate phases. All new semantic receipts
in the live ledger are independently replayed. The history of evolution
receipts is append-only and hash-linked; each records the exact source
commit, semantic-prefix identity, typed expression, behavior fingerprint,
discovered invariant, explicit witness, theorem name and generated Lean
source SHA-256. Every run reconstructs and kernel-checks historical proofs
before adding another letter. The exact checked source can be reproduced
from the recorded source and data. An incompatible source change fails
closed rather than silently rewriting history.

There are two separate jobs on main: read-only candidate generation and
a write-enabled, independent exact-plan replay. The latter only appends
the verified JSON receipt(s) after rerunning Lean at trust zero, auditing
axioms and comparing every new certificate's source and result bytes. The state branch and live upstream
must still match the original snapshot commits. No main writes, code
generated from state, automatic source changes or new external secrets.

## 2. Automatic invariant discovery

For the current alphabet, partition the 256 states by reachability under
the bijective letters. Also build a graph on all 256 bitwise differences:
there is an edge d -> e if some bijective letter f and some input x satisfy
e = f(x) XOR f(x XOR d). Enumerate closed unary components and closed
nonzero difference components of size at most 8. This searches the
invariants anew, using the actual current tables, not a generation-indexed
list of human-selected invariants.

Each discovered relation R is unary membership (ignoring the second
argument), or membership of the XOR difference in the selected component.
All bijective generators preserve R. All other generators have a
concrete collision. Lean proves for arbitrary words that they preserve R
OR are noninjective, using the finite-set fact that injectivity of a
composition implies injectivity of both factors. For the selected
candidate Lean checks a witness violating R and checks involutivity on all
256 inputs; it derives injectivity and nonexpressibility for arbitrary
old words and arbitrary macro dictionaries using the existing
LinearInputOperatorWords theory. The finite graph search is external to
Lean; the selected invariant's closure and separation are kernel checked.

## 3. Dynamic candidate grammar

Every accepted operator automatically supplies a fresh typed observable
terminal, the output of that operator on an input with one target bit
cleared. The grammar constructs a guard from an output bit and a second
input bit (or the constant one), composed by AND or XOR, and conditionally
toggles the target bit. This is an involution because its guard cannot
depend on the target bit. In every cycle the newest four operator
terminals are expanded, 1024 productions each. The full library grows
even while the active search frontier remains bounded. New guards can
depend recursively on previously admitted operator semantics; no
arbitrary generated Python or Lean source is accepted as a recipe.

The search rejects duplicate finite behavior, looks for an invariant
violation, prioritizes preserving as many other discovered invariants as
possible, prefers even swap count and latest-parent rules, and maximizes
changed inputs within that priority. These are search heuristics, not
proofs of usefulness. The winning map is independently evaluated with
a separate arithmetic implementation and must pass the new Lean
certificate. The report counts actual generated and separating
productions per parent.

## Regression and limits

PR CI uses the actual retained semantic seed and an empty history. It
requires two distinct consecutive generations on different synthetic UTC
dates, byte-identical reconstruction of the first proof on restart,
actual enumeration of the new parent symbol's 1024 productions, no
same-day duplication, and rejection of a corrupted record. A separate
preliminary finite exploration of the exact one-receipt seed vocabulary
found seven initial invariants, four further potential consecutive
extensions, and then no remaining invariant in this bounded family.
Those are finite external observations, not claims of Lean CI success
or live production receipts.

After merge the new workflow runs daily at 14:51 UTC (23:51 JST), on
relevant main pushes, or manual dispatch. Automatic runs append at most
one new receipt per UTC date; a manual batch is the only exception.
The maintenance ceiling remains eight total receipts. If no separator is found it
records explicit bounded exhaustion and does not append invented progress.
GitHub delivery is best effort. This is dynamic expansion within a
reviewed meta-grammar and automatic search within two invariant families;
it is not general automatic invention of arbitrary semantic schemas or
invariants, unlimited mathematical discovery, or self-modifying code.
Existing Generic/Meta/Semantic Forge production ledgers are not modified.

## Group-separation fallback

The legacy unary and small-difference search and its certificate source are unchanged.
Only when it finds no separator, inspect exact membership in the affine and even
permutation supergroups. If all bijective letters preserve the four-point XOR
relation, choose a nonaffine candidate, preferring the canonical Toffoli and
preserving parity. Otherwise, if all are even, choose an odd candidate.
The fallback scans the complete archived parent library; the historical four-parent
frontier and source hashes remain valid for legacy certificates. Each candidate
requires independent finite evaluation, involutivity, and a new kernel certificate
of nonexpressibility even with arbitrary compiled macros. Noninjective letters
cannot occur in a word representing a bijection. The four-point proof uses eight
Boolean linear forms, and the sign proof uses explicit transposition products.
No Python claim about membership in an arbitrary generated subgroup is trusted.
The fallback only tests the stated supergroups, and exhaustion is still bounded,
not a general proof of full symmetric-group saturation. The original eight-receipt
maintenance limit and main-only append gate remain unchanged. PR regression
checks the pinned four-generation sequence, both extension certificates,
byte-identical regeneration and corrupted-witness rejection. No state file changes.

## Singular rank after the reversible searches

When the relation and group searches both exhaust their candidates, Evolution
first tries a one-way version of the certified reversible seed. The recipe
`["orient_seed_even", "seed:reversible"]` applies the seed to even inputs and
fixes odd inputs. Its two evaluators must agree on all 256 states. The search
reports this attempt under `search.rank_extension`. The earlier counters retain
their original scope.

Let `r` be the largest image size among the current noninjective letters, or
zero if every letter is a permutation. Every word is injective or factors
through a set of at most `r` elements. A word containing a singular letter has at most
`r` distinct outputs, and a composition of permutations stays a permutation. The new certificate checks each actual
letter using an inverse or an explicit factorization through `Fin r`. A
collision and `r+1` distinct candidate outputs then prove
`ForgeEvolution.candidate_not_word` and `ForgeEvolution.candidate_not_macros`.
The bound is recomputed on replay from the recorded semantic prefix and earlier
evolution receipts.

For [run 48478501670](https://github.com/Sumuji-zkdwn/primitive-lean/actions/runs/48478501670),
the generation-seven comparison has 29 letters and `r = 175`. The oriented
seed maps both 0 and 1 to 1. Its table has 192 outputs. After admission the
bound becomes 192 and the same table is already present.

Once an admitted evolution letter matches the oriented seed on all 256 inputs
and the recorded generation-six parent is available, the rank search uses
`["orient_parent_even", "e:8518173012edf0e77b393ecd"]` instead. It applies
that parent to even inputs and fixes odd inputs. In base four, the output
increases by one exactly when the last digit is 2 and none of the other
three digits is 3. This merges 27 pairs, including 2 and 3 at output 3.
The resulting rank is 229. Against the 33 letters available on 2026-12-13,
the certificate uses the collision and 193 distinct outputs to exceed
the singular bound of 192.

The PR regression starts from the pinned six-generation history, checks both
rank extensions, rejects a substituted parent and replays all eight receipts.
The eight-generation maintenance limit still applies.

## Read-only rank-255 preview

Use snapshots of the eight-receipt Evolution ledger and the complete
Semantic Foundry ledger. From a checkout with the pinned Lean environment,
select a fresh output directory and run

```sh
python -B -m tools.autonomy.forge_lean_evolution --preview-rank255 \
  --state /path/to/forge-lean-evolution-state.json \
  --semantic /path/to/semantic-capability-state.json \
  --day "$(date -u +%F)" --head "$(git rev-parse HEAD)" \
  --output verification/rank255-preview
```

The preview replays the seeds and history, checks the full generation-eight
chain digest and runs the ordinary search against every current letter.
The typed recipe `["restrict_upper_three_zero", "e:52e30d367ff9a3755c40b3c1"]`
retains the eighth operator when the three high base-four digits are zero
and fixes all other inputs. Restricting zero through three high digits in
turn gives idempotents of ranks 229, 247, 253 and 255. The intermediate
tables are diagnostics. Only the last table, changing 2 to 3, is compared
against the original alphabet. The rank-gap certificate uses a collision
and 230 distinct outputs when the singular cap is 229.

The directory `candidate-9/` contains the byte table, Lean source, mapping
and audit log. The preview writes `report.json` with status `RANK255_PREVIEW`
only after the kernel check, axiom audit and finite checks succeed. It
creates no receipt and no `next-state.json`. Manual batch flags are
incompatible with this mode. Both production entry points stop at eight.
The PR regression reconstructs both snapshots from the six-generation
fixture and checks their exact hashes. With 23 semantic receipts the
alphabet has 39 letters and the rank certificate has 48 axiom checks.

### What changes if the candidate is admitted

The field `hypothetical_saturation_finite_checks` records Python evidence.
The Lean certificate covers separation from old words and expanded macros.
The following consequences use finite computations and mathematical arguments.

* Before admission, a word of maximal singular rank has the fiber sizes of
  its first singular letter. The prefix permutes inputs, and the suffix must
  be injective on its image. At rank 229 the observed profile has 27 pairs
  and 202 singleton fibers. Mapping 1 through 27 to 0 has one 28-element
  fiber and 228 singletons, so this equal-rank example is excluded.
* A four-letter permutation has cycle lengths 1, 2 and 253. Its 253rd power
  swaps 119 and 221. The pair orbit covers all 65,280 ordered distinct pairs.
  Inverses of finite permutations are positive powers, so conjugation gives
  every transposition and hence the symmetric group.
* With the additional collapse, conjugation also gives every directed
  elementary merge. Collapse each fiber onto one representative and then
  permute representatives to the desired outputs. This realizes every map
  on 256 states. The singular cap reaches 255 and unrestricted separation ends.
* The next metric is minimum expanded word length, counting each old letter
  and the hypothetical candidate once per use. A target of rank 255 can
  safely discard letters and prefixes of lower rank. Breadth-first search
  over full tables reaches 22 elementary merges through length five. One
  more step excludes the merge of 84 into 87 through length six. The report
  includes a seven-letter realization, so a unit-cost macro for it would
  save six letters per use before charging for the definition.

## Manual bounded batch

Select **Run workflow** on main and choose `generations` from 1 to 5
(default 5). Each successful certificate is kernel- and axiom-audited
before its operator enters the alphabet for the next generation. The
read-only plan and separate privileged replay rebuild the entire batch
from identical upstream snapshots; all new certificates and the final
ledger must match byte-for-byte before one atomic JSON-only append.
Exhaustion stops the batch early; proof failure or a changed upstream
snapshot prevents any append from that batch. The eight-receipt total
cap is unchanged. Automatic runs still refuse a second receipt on an
already-used UTC date, including dates with manual receipts.

The schema retains legacy rows byte-for-byte. Manual rows additionally
record the actual GitHub run ID, one-based batch index and requested
limit, covered by the existing receipt hash. Historical replay checks
monotone dates, contiguous same-run indexes, fixed batch provenance and
bounded counts, and reruns every historical certificate. Retrying an
already-recorded run ID is idempotent, even on a different UTC date.
This is not an unrestricted source-modification mode. PR CI covers a
same-date two-generation batch, recursive alphabet reentry, exact
historical certificate replay, retry idempotence, ordinary date gating,
and malformed batch metadata. All PR tests are read-only.
