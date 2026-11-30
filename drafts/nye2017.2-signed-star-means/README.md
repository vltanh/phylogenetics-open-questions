# Signed Fréchet means on metric stars

**Question:** [`nye2017.2`](https://doi.org/10.1093/biomet/asx047), extending tree-space Fréchet means and PCA to negative weights. **Scope: Partial.** This directory determines every signed squared-distance minimizer on metric stars and proves that a continuous single-valued choice is impossible even on the BHV tripod. General negative-weight BHV optimization and nested PCA remain open.

## Result

For observations `(aᵢ,rᵢ)` on any finite number of rays and arbitrary real weights `wᵢ`, set

\[
W=\sum_iw_i,\qquad Q=\sum_iw_ir_i^2,\qquad
B_a=\sum_{a_i=a}w_ir_i-\sum_{a_i\ne a}w_ir_i.
\]

On ray `a` at radius `r ≥ 0`, the exact objective is `W r² − 2 Bₐ r + Q`.

| Total weight | Complete answer |
| --- | --- |
| `W > 0` | Set `M = max(0, maxₐ Bₐ)`. If `M = 0`, the origin is the unique minimizing metric point. Otherwise every maximizing ray contributes the point at radius `M/W`. Minimum value: `Q − M²/W`. |
| `W = 0` | A minimizer exists exactly when every `Bₐ ≤ 0`. The minimizers are the origin and each entire ray with `Bₐ = 0`. |
| `W < 0` | There is no minimizer. |

The positive-weight-mass criterion is proved for arbitrary ray index types; finite nonempty ray sets give existence by finite maximization. Both the number of observations and the number of rays are unrestricted parameters. Aggregating signed moments gives an exact algorithm using `O(observations + rays)` arithmetic operations. The reference implementation uses rational arithmetic; its execution and operation-count semantics are not mechanized.

The three unit-radius observations on a tripod with weights `(-1, 1+t, 1−t)` have total weight one. Their unique minimizers lie on ray 1 at radius `1+2t` when `t>0`, and ray 2 at radius `1−2t` when `t<0`. At zero there are exactly two minimizers. Their two-sided distance tends to 2, so no minimizer selector is continuous at zero. This is a failure of the proposed statistic, even if an optimization routine computes its global minima exactly.

The obstruction to universal uniqueness holds for **every** finite weight vector with positive total weight and at least one negative coefficient. Put that observation at unit radius on ray 0 and all other observations at the origin. Rays 1 and 2 then each contain a global minimizer at radius `−wⱼ/W`. Thus there is no special class of signed weight vectors with a negative entry that guarantees uniqueness for every tripod dataset.

## Contents and proof coverage

- [`docs/paper.tex`](docs/paper.tex) and [`docs/paper.pdf`](docs/paper.pdf): coherent manuscript with motivation, literature context, proofs, and a theorem-to-Lean map.
- [`lean/SignedStar/Defs.lean`](lean/SignedStar/Defs.lean): star representatives, their verified pseudometric and origin identification, the actual squared-distance objective, and the signed moments.
- [`lean/SignedStar/Main.lean`](lean/SignedStar/Main.lean): objective expansion, all minimizers for positive and zero total weight, finite-ray existence, and the negative-mass obstruction.
- [`lean/SignedStar/Selector.lean`](lean/SignedStar/Selector.lean): exact tripod cases, `no_continuous_selector` using `ContinuousAt` in the verified pseudometric, and the arbitrary-negative-coefficient obstruction `any_negative_weight_nonunique`.
- [`checks/solver.py`](checks/solver.py): exact rational implementation.
- [`lean/palomar/SignedStar/`](lean/palomar/SignedStar/): Challenge, Solution, Comparator configuration, and submission metadata.

The common origin is represented by any ray label with radius zero. `starDist_eq_zero_iff` proves that this is the only duplication. Thus neither the nonuniqueness result nor the continuity obstruction arises from duplicated origin labels. The BHV interpretation of the tripod is cited background; no high-dimensional BHV model is asserted to be formalized.

The Lean continuity theorem is stated on pseudometric representatives. Descent to and lifting from the separation quotient is the standard metric-star interpretation, and is not explicitly formalized. The two minimizing witnesses have strictly positive distance.

All numbered mathematical statements in the manuscript have matching Lean declarations and follow the same proof. Only the standalone Palomar Challenge contains intentional `sorry` placeholders. The Solution imports the library and proves the same statements. Literature novelty and publication suitability require independent review; this draft does not claim the full catalogue question is solved.

## Reproduction

Lean and Mathlib are pinned to `v4.37.0-rc1`.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge.py --check
lake env lake comparator --config=palomar/SignedStar/comparator.json
cd ..
python3 checks/verify.py
cd docs
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

The generated Challenge copies the complete definitions verbatim; Solution theorem statements are generated from the same library declarations. The axiom audit covers all paper results and the submitted selector theorem. Comparator also requires its standard tooling, including bubblewrap and NanoDa. A submission uses this directory's `lean/` as its project root.

The independent Python checks cover 3,375 exact datasets, including 1,506 with a minimum, compare every reported minimizer and a rational comparison grid with the original distance objective, and check 50 two-sided selector examples. These checks supplement the mathematical proof.

## What remains open

The signed objective on a general BHV complex can change its geodesic support across orthants. The star classification does not give a general algorithm for that problem or a nested PCA construction. A next algorithmic target is exact signed squared-distance minimization on arbitrary finite metric trees, followed by higher-dimensional orthant spaces. Any extension through the displayed tripod tie must accept a discontinuity, return a set, or change its target statistic.

## Credits

The-Anh Vu-Le directed the work. OpenAI Codex wrote the mathematical development, code, checks, and manuscript. No human line-by-line review is claimed. Apache-2.0, as in the repository.

## Verification evidence

The complete Lean build, axiom audit, statement checks, sandboxed Comparator, NanoDa, and independent checks passed. See [VERIFICATION.md](VERIFICATION.md) for the exact commit, CI evidence, and scope.
