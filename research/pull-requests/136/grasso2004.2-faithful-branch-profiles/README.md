# When local branch profiles preserve weighted alignment paths

Partial progress on catalogue question **grasso2004.2** (Grasso and Lee, 2004):
replace fixed residue scores with scoring that accounts for branching in
partial-order multiple alignments. The [paper](docs/paper.pdf) gives an exact
diagnostic, a minimum deterministic repair, and a normalized query scorer for
a specified empirical-path interpretation.

The original PO-MSA retains sequence threads and deliberately permits
recombination. The issue studied here arises when a scorer discards those
threads and keeps only node and edge marginals. This package does not claim the
first probabilistic POA model or a complete solution of progressive alignment.
See [source and novelty notes](SOURCE_NOTES.md).

## Results

For nonnegative rational input weights, duplicates aggregate and paths may have
different lengths, including zero.

| Result | Consequence |
|---|---|
| A merge preserves its empirical prefix/suffix table iff every two-by-two minor vanishes | An exact test of when local branch statistics suffice |
| Two incoming histories can share a deterministic state iff their normalized complete continuation laws agree | Necessary and sufficient splitting criterion |
| The distinct `(original vertex, continuation law)` pairs attain the minimum number of tag-preserving deterministic states | A sparse constructive repair with no unsupported empirical paths |
| An explicit variable-length generator reproduces the supplied complete-path law | The construction derives from the original records, including stopping |
| A fixed proper query channel gives likelihood ratio `E = mixture / null` with `Pr(E ≥ t) ≤ 1/t` | A finite null bound with no branch-count factor |
| Two complementary paths through `k` diamonds give a local model with unsupported mass `1 − 2^(1−k)` | Local marginals can hide exponential recombination mass; for `k ≥ 2`, different template pairs have identical statistics |

The general rank-one, probabilistic-automata and likelihood-ratio principles
are established mathematics. The contribution is their explicit POA fidelity
criterion, repair, obstruction and reproducible scoring implementation.

## Run the implementation

From this directory, Python 3.10 or later suffices:

```sh
python3 checks/profile.py checks/example.json
python3 checks/verify.py
```

The example has two linked paths, `A0 → join → A1` and `C0 → join → C1`.
The diagnostic splits `join` into two states and returns a distinguishing
continuation event with conditional probabilities `1` and `0`. The evaluator
uses exact fractions and a substitution/deletion channel with arbitrary
rational emission profiles. It includes empty queries and deletion probabilities
zero and one; it has no insertion operation.

For `N` records and `T = 1 + Σ |path_i|`, the trie and refined automaton have
at most `T` states. Construction uses expected `O(N + T log T)` structural
work and `O(N + T)` input-inclusive storage, before rational bit costs and
printed witness output. The `N` term covers empty input records. Parent
pointers and iterative witness extraction avoid quadratic prefix storage and
Python recursion limits. On a refined graph with `V` states and `E` edges,
query length `m` takes `O((m+1)(E+V))` arithmetic operations and `O((m+1)V)`
storage. These operation counts and program refinement are not Lean theorems.

## Proof and verification status

The [54-theorem map](THEOREM_MAP.md) links every finite algebraic paper result
to complete Lean proof-term drafts. The [Challenge](lean/palomar/BranchProfiles/Challenge.lean)
and [Solution](lean/palomar/BranchProfiles/Solution.lean) are independent modules
with identical concrete definitions and theorem signatures; each imports only
Mathlib. The Solution has no admissions or custom axioms. Challenge theorem
holes are intentional.

**Lean compilation, kernel verification, executed axiom inspection, Comparator
and NanoDa have not been run**, as requested. Source review is not a substitute
for those checks. Lean and Mathlib are pinned, including the dependency
manifest. [VERIFICATION.md](VERIFICATION.md) records source review and exact
checks; [SUBMISSION.md](SUBMISSION.md) explains the prepared Palomar package.

The executed exact checks cover 6,710 weighted ensembles, 71,680 path-probability
comparisons, 4,799 distinguishing witnesses, 2,364 channel comparisons,
728 merge tables, 3,125 calibration cases, 12 diamond sizes and a 5,002-vertex
path. An independent root review tested a separate 546-ensemble diamond family.

## Reproduce packaging

```sh
python3 lean/scripts/sync_submission.py --check
python3 checks/audit.py
python3 checks/package.py
```

The audit needs PyYAML and jsonschema, listed in `checks/requirements.txt`.
It performs source/metadata checks and does not invoke Lean. The deterministic
archive is `submission.zip`, with `PACKAGE_MANIFEST.json` and
`submission.sha256`. Rebuild the PDF using `pdflatex -interaction=nonstopmode
-halt-on-error paper.tex` twice from `docs/`.

## Remaining work

The original scoring request remains open at the level of an integrated,
validated progressive POA method. Next steps include model fitting, insertion
channels, profile/profile alignment integration, and biological sensitivity
and accuracy experiments. The finite null bound requires a fixed reference,
prior, channel and null independent of the scored query; it alone gives no
power guarantee. No optimality over arbitrary hidden-state models is claimed.

## Credits and license

The-Anh Vu-Le directed the work. OpenAI Codex agents authored the mathematics,
Lean source, implementation and manuscript, and performed separate source and
computational reviews. No human expert endorsement is claimed. Production and
source provenance are recorded in the metadata. Apache-2.0: [LICENSE](LICENSE).
