# Robust sticky star means for fully resolved clock trees

This package addresses **monod2026.5**: the extent of stickiness of squared tropical Fréchet means. For every number of taxa `n ≥ 3`, it gives a sample of positive, fully binary ultrametric trees with a **unique star mean**, stable under an explicit open set of branch-height and weight perturbations within their ultrametric topology cells.

**Status:** mathematical and Lean-source review, exact computational checks, and independent submission statements. The Lean draft is **uncompiled**. No kernel verification, Comparator/NanoDa execution, human review, or Palomar submission is claimed.

## Main result

Use all ordered distinct taxon triples `t=(r,a,b)` as an indexed sample, with `M=n(n−1)(n−2)` observations. In sample `t`, the designated deepest cherry is `ab` and the root outgroup is `r`. Assume its minimum is `ℓ_t`, maximum is `h_t`, and every pair through `r` attains that maximum. Write `R_t=h_t−ℓ_t`. For nonnegative observation weights, define

\[
F(v)=\sum_t w_t\,d_{\rm tr}(v,u^t)^2,
\qquad E=\sum_t|2w_tR_t-2|.
\]

The paper and Lean draft prove the actual objective inequality

\[
F(v)\ge F(0)+(1/3-E)\operatorname{osc}(v)
\]

for **every symmetric candidate array**, throughout the ambient projective space. Thus `E<1/3` certifies the star as the unique mean. If an approximate solution has objective gap at most `ε`, its tropical distance to the star is at most `ε/(1/3−E)`. The constant is conservative; optimal thresholds remain open.

An explicit all-`n` family sets taxon heights to `2` at `r`, `1` at both `a,b`, and `1+(x+1)/(n+1)` at every other taxon, then takes `u_xy=max(q_x,q_y)`. Every input is a positive binary caterpillar with distinct internal heights. Its range is one, so unit weights give `E=0`. The two cherry orders give repeated trees in the base multiset; each observation can subsequently be perturbed independently.

Only the extrema enter the certificate. Intermediate branch heights and binary refinements may vary while preserving the designated extrema. Checking a supplied indexed family costs `O(M n²)` comparisons/arithmetic operations. This is a sufficient exact-mean certificate for the stated class, not a general optimizer.

## Why this question and what is already known

The original source is Monod, Lin, Yoshida and Kang, [*Tropical Geometry of Phylogenetic Tree Space: A statistical Perspective*](https://doi.org/10.1007/s10013-026-00795-w), Section 6. The question includes computation as well as stickiness.

General exact computation is already developed by Ferry, Lin, Améndola, Monod and Yoshida in [*Tropical Fréchet Means: a polyhedral approach to exact optimization*](https://doi.org/10.1016/j.jsc.2026.102572). That route was excluded. Talbut, McCormack and Monod's [November 12, 2026 revision](https://arxiv.org/abs/2603.15785v2), Section 8, still identifies tree-supported uniqueness and stickiness, especially ultrametric support, as future work. Generic ambient uniqueness criteria and subgradient arguments are credited background.

The proposed contribution is the explicit all-`n` extremum-pattern certificate, global objective gap, and open fully binary clock-tree family. Literature and repository checks did not find this construction. This is a bounded novelty assessment, not a guarantee of first priority.

## Scope that matters

- The objective is a **sum of squared** tropical distances, not an unsquared Fermat–Weber objective.
- Candidate means range over the whole ambient symmetric projective space, so the conclusion also holds when candidates are restricted to ultrametrics or the larger tree space.
- The open **input** neighborhood is relative to fixed strict ultrametric topology cells. Arbitrary nonclock perturbations are not covered.
- All coordinates are off-diagonal. The zero array represents the projective star class; a positive constant gives a positive star tree metric.
- The indexed sample contains `M` observations, not `M` distinct trees. Both cherry orders are retained, and their weights/branches can vary separately.
- This gives robust existence for all taxon counts, not a classification of all sticky distributions or optimal sample sizes.

## Paper and matching formal draft

`docs/paper.tex` and `docs/paper.pdf` contain the complete proof and source discussion. The Lean modules are:

| Module | Contents |
| --- | --- |
| `StickyStar.Defs` | Actual finite extrema, tropical distance, weighted objective, and explicit coefficient error |
| `StickyStar.Finite` | Attainment, projective zero criterion, and ordered-triple sum identities |
| `StickyStar.Triangles` | Triangle regrouping and ambient coercivity |
| `StickyStar.Gap` | Actual squared-distance support, robust global inequality, uniqueness, and approximate-mean error |
| `StickyStar.Construction` | Explicit heights, distinct intermediate levels, ultrametric coordinates, extrema, and all-`n` mean theorem |

The independent Challenge and Solution repeat the definitions and use identical theorem signatures. No desired subgradient condition or conclusion is assumed. The paper's finite numeric robustness condition is exactly the formal condition `coefficientError < 1/3`.

Classical graph realization from strict ultrametric heights, the count of ordered triples, elementary openness of strict continuous inequalities, and operation counts are explained background interpretations. They are not presented as additional Lean formalizations. The draft uses Lean/Mathlib `v4.37.0-rc1`.

## Reproduction and evidence

```sh
python3 checks/verify.py
python3 lean/scripts/sync_submission.py
python3 checks/source_audit.py
python3 checks/package_submission.py --check
```

The exact-rational checker passed on **420 constructed trees**, **756 exhaustive three-level candidate arrays**, **175 additional rational arrays**, and **40 perturbed families**, checking **971 actual objectives**. It independently recomputes distances, cyclic sums, support inequalities, the robustness margin, and the approximate-solution estimate. Negative controls show that dropping the complete triple design or heavily overweighting one sample can destroy star optimality. See `checks/results.json`.

The submission archive, metadata, and future verification commands are described in `SUBMISSION.md`. Static checks are distinct from Lean elaboration and kernel checking. No compilation is needed for this draft stage and none was performed.

## Remaining questions

Optimal constants and sample sizes; necessary and sufficient criteria for arbitrary samples; partially resolved mean strata; nonclock input perturbations; and biologically grounded sampling laws remain open. A general optimizer and generic polytope-norm uniqueness theory are prior work rather than claims of this package.
