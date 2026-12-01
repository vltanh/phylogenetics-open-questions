# A common atom in balanced split scores

**Question:** `allman2017.1` — understand the distribution of true split scores under a fixed substitution model, with known or unknown tree parameters.

**Status:** a substantial partial result, with a complete uncompiled Lean proof draft. The full score distribution remains open.

## Main result

An exact certificate identifies alignments on which every sufficiently balanced flattening split score is identical. If every pair of distinct observed site patterns agrees on fewer than `b` taxa, restriction to every set of at least `b` taxa is injective. Every flattening whose two sides each contain at least `b` taxa is then diagonal up to row/column permutations and zero padding.

For positive pattern weights `w`, its singular values are exactly those weights. Consequently every eligible split has squared rank-`r` score

`1 − (sum of the r largest squared weights)/(sum of all squared weights)`.

This equality survives **every site bootstrap resample and every nonnegative reweighting**. The all-zero weighting uses the explicit score-zero convention.

For `N ≥ 1` independent sites on `n = 2m` taxa under a Jukes–Cantor tree with pendant fidelity `1/3`, the whole vector of balanced rank-four scores has the common value

`sqrt(1 − min(4,N)/N)`

with probability at least `1 − choose(N,2)(8/9)^m`, uniformly over topology and internal parameters. The proof conditions on the actual ancestral DNA states and multiplies pendant-edge transition probabilities. It does not replace the tree by independent leaves or an assumed Bernoulli law.

This probability bound uses the collision event on **all `N` original sampled columns before duplicates are merged**. On that event the original columns are necessarily distinct, so `D=N` and all weights equal one. The deterministic weighted diagnostic separately checks the support after duplicate columns are combined.

For `M` candidate central splits, any estimator using only that score vector, including its independent bootstrap versions, has uniform-prior success at most `δ + (1−δ)/M`, where `δ = min(1, choose(N,2)(8/9)^m)`. Distinguishing even two candidates with success at least `2/3` therefore requires

`N² ≥ (2/3)(9/8)^m`.

## A contrasting constructive result

The paper constructs strictly positive binary trees with pendant fidelity `1/3`, central fidelity `1/2`, and other internal fidelity `1−1/(8n)`. Within-side and cross-side match probabilities are separated by at least `1/32`.

An anchor taxon and a threshold of `59/192` recover the **central split** from the original site matches in `O(nN)` time. The failure probability is at most

`2(n−1) exp(−N/2048)`.

Thus `N ≥ 2048 log(2(n−1)/ε)` suffices for failure probability at most `ε`. The Lean source applies Mathlib’s bounded-variable and independent-sum sub-Gaussian results and derives both tails; this result does **not** assume the desired tail bound.

At `n = 1024` and `N = 40,000`, the bounds are below `5.17 × 10⁻¹⁸` for failure of the score-collapse event and below `6.74 × 10⁻⁶` for failure of the anchor reconstruction. The family allows within-side internal lengths to shrink with `n`. No claim of whole-topology recovery or a uniform lower bound on every internal length is made.

## Files

| Deliverable | Location |
|---|---|
| Seven-page draft paper | [docs/paper.pdf](docs/paper.pdf), [TeX](docs/paper.tex) |
| Scope and exact formal boundary | [docs/SCOPE.md](docs/SCOPE.md) |
| Primary-source and prior-work screen | [docs/SOURCES.md](docs/SOURCES.md) |
| Review and verification record | [docs/REVIEW.md](docs/REVIEW.md) |
| Exact diagnostic CLI | [checks/diagnose.py](checks/diagnose.py) |
| Reproducible checks | [checks/verify.py](checks/verify.py), [results](checks/verification.json) |
| Example with 16 patterns and six taxa | [checks/example.json](checks/example.json), [result](checks/example-result.json) |
| Modular Lean proofs | [lean/SplitCollapse](lean/SplitCollapse) |
| Independent Palomar Challenge/Solution | [lean/palomar/SplitCollapse](lean/palomar/SplitCollapse) |
| Submission guide | [SUBMISSION.md](SUBMISSION.md) |
| Complete deterministic package | [submission.zip](submission.zip), [MANIFEST.sha256](MANIFEST.sha256) |

## Exact diagnostic

```sh
python checks/diagnose.py checks/example.json
```

The input contains alignment **columns**, each a string indexed by taxa. Optional weights accept exact integers, decimal strings, or rational strings. Duplicate columns are combined, and zero-weight columns are removed. The default minimum side size is `floor(n/2)`; the rank threshold defaults to four.

The example certifies all ten balanced splits of six taxa, with common squared score `3/4`. A failed certificate means **unresolved by this diagnostic**; it does not establish different scores. The diagnostic characterizes injectivity of every size-`b` restriction, rather than every possible accidental score tie. Its worst-case work is `O(D²n)` for `D` distinct patterns.

## Validation

The diagnostic itself uses only the Python standard library. Reproducing all checks needs Python 3.11 or later and the versions in [checks/requirements.txt](checks/requirements.txt): NumPy for the numerical SVD cross-check, and PyYAML plus jsonschema for metadata validation.

Run from this directory:

```sh
python -B checks/verify.py
python -B lean/scripts/sync_submission.py
python -B checks/source_audit.py
python -B checks/package.py
python -B checks/archive_audit.py
```

These commands do not invoke Lean. Independent checks passed for:

| Check | Cases |
|---|---:|
| Exhaustive certificate equivalences | 5,209 |
| Exact empirical Gram matrices | 756 |
| Nontrivial direct SVD cross-checks | 60 |
| Exact JC leaf moments / compositions | 320 / 400 |
| Conditional tip outcomes / tail bounds | 33,824 / 48 |
| Site pairs under an actual JC quartet | 65,536 |
| Positive binary-path inequalities | 2,135 |
| Common-component decision bounds | 2,565 |

All listed arithmetic is exact except the explicitly identified numerical SVD cross-checks. The source audit confirms 69 complete library theorem bodies, 36 independent Palomar targets, identical statement headers and shared definitions, Mathlib-only standalone imports, the official v0.4 metadata schema, and pinned dependencies. The Solution has no `sorry`, `admit`, added axioms, unsafe definitions, or `native_decide`.

**No Lean elaboration, compilation, kernel check, axiom audit, Comparator, or NanoDa run has occurred.** “Source reviewed” and successful independent computations are not kernel verification.

## Scope and provenance

The lower bound concerns the designated vector of sufficiently balanced flattening scores and its bootstrap versions. It does not cover unbalanced scores, subflattenings, or methods that access other alignment features. It identifies a large common atom, not the full sampling law or a matching upper sample bound for score-only inference.

The paper defines the computational flattening by observed-row/column compression exactly as the Lean code does; it explicitly justifies that zero padding adds only zero singular values. The formal tree-model objects are literal four-state ancestral/tip mixtures and JC path kernels. The binary graph construction, internal-edge count, and standard independent-site interpretation are given explicitly in the paper; no separate general tree graph simulator is formalized.

Author/maintainer: **The-Anh Vu-Le**. Research and proof drafting used **ChatGPT** at the maintainer’s direction, with independent agent review. No independent human review, original-author endorsement, external submission, or proof-assistant acceptance is claimed. License: the parent repository’s Apache-2.0 license.
