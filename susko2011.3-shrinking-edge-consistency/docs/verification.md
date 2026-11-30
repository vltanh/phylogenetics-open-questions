# Verification record

Date: 29 November 2026. No Lean compilation, kernel audit, Comparator execution or external Palomar submission was performed.

## Mathematical and source review

The research agent drafted the finite likelihood, iid moments, separation and limit arguments. The integrating agent independently drafted the actual arbitrary-$r$ quartet model bridge. Each reviewed the other's source. The core mathematical identities were also checked with exact rational calculations.

The review checked support compatibility before taking likelihood logarithms, so Lean's totalized `Real.log 0` cannot turn an impossible fitted observed pattern into a finite-likelihood competitor. The true product likelihood is proved positive, then the fitted probability of every observed pattern is proved positive. Zero fitted coordinates with zero counts are allowed.

The centered Cauchy argument bounds every likelihood-superior fitted law at once. No random fitted parameter is treated as fixed. The iid moment formula is derived from the recursive finite law; it is not a theorem hypothesis. The two wrong-topology invariant identities are derived from the explicit hidden-state model and leaf permutations. The final ML predicate quantifies over the complete continuous five-edge cube, and a compactness proof supplies an actual global maximizer.

Relevant pinned Mathlib APIs were inspected in source, including the finite Cauchy inequality, `Real.log_sqrt`, `Real.log_le_sub_one_of_pos`, `mul_self_le_mul_self`, finite sum/product identities, compact extreme values and the order-limit comparison lemmas. Remaining verification risk is uncompiled Lean elaboration, especially the larger `simp`, `rw` and polynomial-continuity tactic blocks. Source review cannot certify those blocks' kernel acceptance.

## Independent exact checks

`python3 checks/verify.py` passed:

| Check | Cases |
|---|---:|
| Rational equal-input kernel semigroup identities | 725 |
| Actual quartet distributions, six correlations and invariants, $r=2,3,4$ | 72 |
| Wrong-topology separation with independently chosen fitted parameters | 48 |
| Exact product-likelihood localization inequalities | 3,669 |
| Among those, fitted laws with zero coordinates | 1,800 |
| Exact multinomial Pearson expectations | 36 |
| Datasets with actual product-likelihood fits on a finite parameter grid | 40 |

These are independent arithmetic/formula checks. Finite-grid fitting is not substituted into the theorem, and the grid is not a continuous-ML verifier.

## Package checks

`python3 lean/scripts/sync_challenge.py` generated 33 designated targets. `python3 lean/scripts/check_sources.py` passed exact target-header comparison, independent copied-definition comparison, no forbidden holes/axioms in the proof library or Solution, comparator alignment, and the pinned Mathlib commit. Challenge-only placeholders are intentional exercise targets; no Challenge placeholder is imported by the Solution.

The paper's ten numbered mathematical statements are mapped in `theorem-map.md`. Standard compact ML existence is also a designated target. The PDF is generated from the included LaTeX and visually inspected separately. The pinned environment is Lean `v4.37.0-rc1` and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

## Final integration review

The integrating agent reran the independent exact checks and the 33-target source audit successfully. The metadata validates against the official `formalization.yaml` v0.4 JSON schema, and its alignment list matches the Challenge/Solution targets. All six rendered manuscript pages were inspected. The implementation and solution source have no declared proof holes or new axioms; the draft remains uncompiled. The deterministic archive is checked byte for byte against the packaged sources, and the PR is restricted to this question directory.
