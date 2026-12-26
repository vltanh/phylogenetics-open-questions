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

## Initial package checks

`python3 lean/scripts/sync_challenge.py` generated 33 designated targets. `python3 lean/scripts/check_sources.py` passed exact target-header comparison, independent copied-definition comparison, no forbidden holes/axioms in the proof library or Solution, comparator alignment, and the pinned Mathlib commit. Challenge-only placeholders are intentional exercise targets; no Challenge placeholder is imported by the Solution.

The paper's ten numbered mathematical statements are mapped in `theorem-map.md`. Standard compact ML existence is also a designated target. The PDF is generated from the included LaTeX and visually inspected separately. The pinned environment is Lean `v4.37.0-rc1` and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

## Initial package integration review

The integrating agent reran the independent exact checks and the 33-target source audit successfully. The metadata validates against the official `formalization.yaml` v0.4 JSON schema, and its alignment list matches the Challenge/Solution targets. All six rendered manuscript pages were inspected. The implementation and solution source have no declared proof holes or new axioms; the draft remains uncompiled. The deterministic archive is checked byte for byte against the packaged sources, and the PR is restricted to this question directory.


## General Markov continuation

Overall result status: **Partial**. Added the actual joint-internal-state model, six pair-matrix factorizations, determinant separation, unrestricted fitted-Markov risk, stationary moving-edge matrices, and full-pattern quartet witnesses. The matrix and determinant APIs were inspected in the pinned Mathlib source. No Lean executable was invoked.

`python3 checks/verify_general.py` passed exact rational checks:

| Check | Cases |
|---|---:|
| Arbitrary internal joint laws and stochastic pendant kernels | 18 |
| Pair-matrix factorizations | 108 |
| True determinant-gap identities | 18 |
| Wrong-topology identities with singular pendant matrices | 18 |
| Determinant Lipschitz comparisons | 216 |
| Nonuniform stationary signal formulas | 15 |
| Actual five-leaf marginal identities | 3 |
| Full-pattern discordant-quartet witnesses | 3 |
| Negative-signal pendant determinant example | 1 |

The Challenge/Solution now have **53** matching targets, and the definition synchronization and source audit pass. The generic witness theorem has explicit marginal-model hypotheses; the manuscript's graph and CTMC instantiation uses stated background interfaces. No rate-mixture claim is made. The updated manuscript has fifteen numbered results and nine pages. The integrating agent independently reviewed all four general-model source modules and found no mathematical defect in the pair factorizations, signed determinant bounds, wrong-topology swaps, or marginal contraction. The optional absolute-signal strengthening was then synchronized across all 53 targets. The metadata passed the official v0.4 schema, and its alignment exactly matches the target manifest. All nine pages of the expanded PDF were rendered and visually inspected; the new determinant and witness pages were also inspected at full resolution. There are no unresolved references or overfull boxes. The updated archive is rebuilt by the coordinator after this review. All Lean remains uncompiled.

## Continuation integration review

The coordinator reviewed the final absolute-signal statements and all nine
rendered pages, reran the 53-target source audit and the exact general-Markov
checks, and independently validated the v0.4 metadata. The full-tree argument
uses the same projected-law hypotheses as the Lean witness theorem. The final
archive was regenerated and checked byte-for-byte before updating PR #216.
