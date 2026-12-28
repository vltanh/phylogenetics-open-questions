# A common atom in balanced split scores

This gives a partial answer to allman2017.1. It identifies a common atom in the distribution of true split scores under Jukes–Cantor sampling. The distribution at arbitrary parameters and away from that atom remains open.

## Main result

An exact certificate identifies alignments on which every sufficiently balanced flattening split score is identical. If every pair of distinct observed site patterns agrees on fewer than `b` taxa, restriction to every set of at least `b` taxa is injective. Every flattening whose two sides each contain at least `b` taxa is then diagonal up to row/column permutations and zero padding.

For positive pattern weights `w`, its singular values are exactly those weights. Consequently every eligible split has squared rank-`r` score

`1 − (sum of the r largest squared weights)/(sum of all squared weights)`.

This equality survives **every site bootstrap resample and every nonnegative reweighting**. The all-zero weighting uses the explicit score-zero convention.

For `N ≥ 1` independent sites on `n = 2m` taxa under a Jukes–Cantor tree with pendant fidelity `1/3`, the whole vector of balanced rank-four scores has the common value

`sqrt(1 − min(4,N)/N)`

with probability at least `1 − choose(N,2)(8/9)^m`, uniformly over topology and internal parameters. The proof conditions on the ancestral states and multiplies the conditional pendant-edge transition probabilities.

This probability bound uses the collision event on **all `N` original sampled columns before duplicates are merged**. On that event the original columns are necessarily distinct, so `D=N` and all weights equal one. The deterministic weighted diagnostic separately checks the support after duplicate columns are combined.

For `M` candidate central splits, any estimator using only that score vector, including its independent bootstrap versions, has uniform-prior success at most `δ + (1−δ)/M`, where `δ = min(1, choose(N,2)(8/9)^m)`. Distinguishing even two candidates with success at least `2/3` therefore requires

`N² ≥ (2/3)(9/8)^m`.

## Central-split recovery from site matches

The paper constructs strictly positive binary trees with pendant fidelity `1/3`, central fidelity `1/2`, and other internal fidelity `1−1/(8n)`. Within-side and cross-side match probabilities are separated by at least `1/32`.

An anchor taxon and a threshold of `59/192` recover the **central split** from the original site matches in `O(nN)` time. The failure probability is at most

`2(n−1) exp(−N/2048)`.

Thus `N ≥ 2048 log(2(n−1)/ε)` suffices for failure probability at most `ε`. The Lean proof derives both tails using Mathlib’s bounded-variable and independent-sum sub-Gaussian results.

At `n = 1024` and `N = 40,000`, the bounds are below `5.17 × 10⁻¹⁸` for failure of the score-collapse event and below `6.74 × 10⁻⁶` for failure of the anchor reconstruction. Within-side internal branch lengths shrink as the number of taxa grows.

## Exact diagnostic

```sh
python3 algorithm/diagnose.py examples/example.json
```

The input contains alignment **columns**, each a string indexed by taxa. Optional weights accept exact integers, decimal strings, or rational strings. Duplicate columns are combined, and zero-weight columns are removed. The default minimum side size is `floor(n/2)`; the rank threshold defaults to four.

The example certifies all ten balanced splits of six taxa with common squared score 3/4. The diagnostic tests injectivity of each restriction of size b. It leaves the score equality undetermined when this certificate fails. Its worst-case work is `O(D²n)` for `D` distinct patterns.

## Build and verify

The [paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex) give the scope and proofs. Lean, NanoDa and verified Con-Ron accepted 36 statements covering the restriction and spectral identities, the finite-model score atom, the decision bound, and the central-split recovery guarantees. The paper supplies the tree construction and the conditional interpretation of the JC kernels.

~~~sh
sha256sum -c submission.sha256
sha256sum -c MANIFEST.sha256
cd lean
lake exe cache get
lake build
lake comparator --config=palomar/SplitCollapse/comparator.json
~~~

The [source archive](submission.zip) includes the paper, diagnostic and pinned Lean project. The [formalization metadata](lean/palomar/SplitCollapse/formalization.yaml) links each target to the manuscript.
