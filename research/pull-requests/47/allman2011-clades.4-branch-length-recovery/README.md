# Branch lengths from complement-clade probabilities

**Question:** `allman2011-clades.4`, the branch-length identifiability question in Section 7 of Allman, Degnan, and Rhodes (2011), [DOI 10.1016/j.jtbi.2011.08.006](https://doi.org/10.1016/j.jtbi.2011.08.006).

**Result:** an arbitrary-dimensional class has a global inverse from just one marginal clade probability per unknown edge, with an explicit stability bound.

## Exact scope

The known topology has `r ≥ 1` disjoint two-tip clades, each attached directly to a common root, and `s ≥ 1` singleton anchors. There are `n = 2r+s` sampled tips and `r` unknown cherry-stem coalescent lengths. Equivalently, it is a star species tree with two samples in each of `r` populations and one sample in each of `s` other populations.

**For `r+s > 2`, the root is a polytomy, or has only zero-length resolutions. This does not settle branch-length identifiability for arbitrary positive-length binary species trees.** The cherry pairing and anchor labels are known. Single-lineage pendant edges are not identifiable parameters of this model.

Let `xᵢ = exp(−tᵢ)` and let `Qᵢ` be the marginal probability of the full-taxon clade obtained by deleting one specified tip of cherry `i`. For every pair of split-probability vectors in the **closed cube**, the paper proves

\[
\|Q(x)-Q(y)\|_1\ \geq\ c_{r,s}\|x-y\|_1,
\qquad c_{r,s}=\frac{2s}{n(n-1)(n-2)}>0.
\]

Thus the **r raw clade probabilities** identify all `r` split probabilities globally, including boundary faces, and all positive finite branch lengths. No anchor-deletion probability or gene-tree joint distribution is required. Given a candidate `y` and an exact feasible target `q=Q(x)`, its forward residual certifies `‖y−x‖₁ ≤ ‖Q(y)−q‖₁/c`. The bound concerns split probabilities; it is not uniform for lengths near an infinite-edge limit.

## Why the result is specific to clades under ILS

The proof derives the probability that a focal singleton avoids root mergers until all other lineages form a clade: `w(K)=2/[K(K−1)]`. A pre-root cherry containing the omitted tip is incompatible with the target deletion clade. With independent cherry split states `S`, the observed marginal is therefore

\[
Q_i(x)=\sum_S 1_{i\in S}\,w(r+s+|S|)\prod_{j\in S}x_j\prod_{j\notin S}(1-x_j).
\]

For every subset `I`, the sum of its marginals increases at a uniform positive rate in selected coordinates and decreases in unselected coordinates. A finite coordinate telescope and the sign partition of `x−y` give the inverse bound. The proof uses actual coalescent weights and Boolean split events; injectivity is not an assumed property of a generic model.

## Contents and verification status

- [Draft paper](docs/paper.tex), with seven numbered results and a Lean correspondence table.
- [Canonical Lean definitions](lean/CladeLengths/Defs.lean) and [main import](lean/CladeLengths/Main.lean).
- [Standalone Challenge](lean/palomar/CladeLengths/Challenge.lean), [Solution](lean/palomar/CladeLengths/Solution.lean), [comparator configuration](lean/palomar/CladeLengths/comparator.json), and [v0.4 metadata](lean/palomar/CladeLengths/formalization.yaml).
- [Calculator](checks/calculator.py), [independent checks](checks/exact_checks.py), and [check results](checks/exact-check-results.json).
- [Research and remaining questions](docs/research-notes.md).

**Lean status: source-reviewed, uncompiled proof draft.** There are no `sorry` declarations or added axioms in the library or Solution. The Challenge has 31 intentional theorem holes and imports only Mathlib; its definitions are copied directly from the canonical file, and its target signatures match the Solution textually. No compilation, kernel verification, axiom-audit execution, or Palomar comparator execution has been performed. The future audit script is provided, not presented as an audit receipt. Lean and Mathlib are pinned to the reference layout's `v4.37.0-rc1`, with Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` in the manifest.

The finite formal core covers pair counts, root-survival recurrence, actual tip-set incompatibility, Bernoulli mixtures, vertex and coordinate bounds, the finite global inverse proof, and endpoints. The continuous-time MSC measure, independence across separate population branches, and exponential pair waiting law are the cited process interface. The Python optimizer, operation counts, and floating-point arithmetic are not Lean-extracted or formally verified.

## Reproduce the checks

From this directory:

```sh
python lean/scripts/sync_package.py --check
python checks/exact_checks.py
```

The exact tests use standard-library rational arithmetic; numerical round trips additionally need NumPy and SciPy. The independent labelled-block recursion checks 35 root complement events and 96 conditional cherry-star deletion events. Further checks cover 6,372 vertex differences, 630 rational forward/inverse comparisons, and 2,520 endpoint tests. Six numerical round trips through `r=16` recovered split vectors with observed total error below `4e-15`. These finite checks do not establish arbitrary-dimensional theorems or kernel verification.

## Use the calculator

```sh
python checks/calculator.py forward --s 1 --x 1/3,2/3
python checks/calculator.py recover --s 1 --q 11/270,13/135
python checks/calculator.py certify --s 1 --x 1/3,2/3 --q 11/270,13/135
```

The forward mode uses exact rational polynomial division in `O(r²)` arithmetic operations. The numerical fitting mode recomputes leave-one-out distributions by a stable positive-coefficient dynamic program and returns the residual; optimizer convergence is not guaranteed. `certify` computes the rational residual bound exactly, conditional on the target being in the stated model image. Arbitrary empirical frequencies need not lie in that image. Gene-tree estimation error and statistical sampling guarantees require additional observation assumptions.

## What remains open

The original arbitrary-binary-tree conjecture remains unresolved here, as do positive-length resolutions between cherry ancestors. The unanchored case `s=0` and a globally convergent contraction solver are promising extensions but are not claimed. This work is a partial answer to the original question with unrestricted parameter dimension, a smaller sufficient set of observables, and a quantitative inverse bound.

## Submission files

- [Rendered draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Submission archive](submission.zip), [archive checksum](submission.sha256), and [file manifest](MANIFEST.sha256).
- [Verification record](checks/verification.json).

Run `python3 checks/package.py` to reproduce and verify the archive after rendering the paper. The package is ready for submission review; compilation and external submission remain separate.
