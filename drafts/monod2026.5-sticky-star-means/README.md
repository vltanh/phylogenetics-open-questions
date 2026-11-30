# Global star means for exchangeable ultrametric laws

This package addresses **monod2026.5**: the extent of stickiness of squared tropical Fréchet means. For every `n ≥ 3`, **every label-exchangeable ultrametric probability law with a finite tropical second moment has a unique global star mean**. A positive probability of nonstar trees gives an explicit linear objective gap. The package also gives an open family of fully binary clock-tree samples with a practical certificate for a unique star mean.

**Result status: Partial.** The exchangeable population class and an open class of finite clock-tree samples are settled by the draft; general nonexchangeable laws, nonclock perturbations, and partially resolved mean strata remain open. The mathematical and Lean-source arguments have agent review and exact computational checks. The Lean draft is **uncompiled**. No kernel verification, Comparator/NanoDa execution, human review, or Palomar submission is claimed.

## Exchangeable population theorem

Let `μ` be any probability law on ultrametric arrays invariant under **all leaf-label permutations**. Put

\[
R(u)=\operatorname{osc}(u),\qquad
F_\mu(v)=\mathbb E_\mu[d_{\rm tr}(v,U)^2],\qquad
T=n(n-1)(n-2).
\]

Assume `E[R²] < ∞`. For every symmetric candidate array `v`, the paper and Lean draft prove

\[
F_\mu(v)\ge F_\mu(0)+\frac{\mathbb E[R]}{3T}\operatorname{osc}(v),
\qquad F_\mu(0)=\mathbb E[R^2].
\]

Here `T` counts **ordered** triples. The coefficient is deliberately conservative. If the law has positive nonstar mass, `E[R]>0`, so the gap is linear, the star is the unique global mean, and an objective error at most `ε` gives distance to the star at most `ε/(E[R]/(3T))`. If every input is projectively a star, the exact objective is `osc(v)²`: uniqueness still holds, with a quadratic gap.

The proof identifies a global-minimum pair `ab` and two global-maximum pairs `ra,rb` in **every** nonstar ultrametric. This yields an actual squared-distance support involving `v_ab−min(v_ra,v_rb)`. Permutation transitivity and a finite double sum average this support over all ordered triples. Integrating the orbit inequality proves the population result. Measurability and all needed integrability are derived in the Lean draft from finite second moment; no objective-average identity or coercivity conclusion is assumed.

The result covers arbitrary mixtures, continuous exchangeable height distributions with the stated moment, balanced root splits, and unresolved trees. A fixed topology or complete root outgroup is unnecessary. A finite sample drawn from such a law need not have an exchangeable **empirical** measure, so this theorem concerns the population or an exactly symmetrized sample. It does not assert a finite-sample stickiness rate. Biological applications must establish label exchangeability separately; no star conclusion is inferred for a multispecies coalescent on a specified nonstar species tree.

## Robust finite-sample certificate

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

The proposed contributions are the explicit all-`n` extremum-pattern certificate and open fully binary clock-tree family, together with the global linear star gap for the entire class of exchangeable ultrametric laws with finite second moment. Primary-source and repository checks did not locate these results. This is a bounded novelty assessment, not a guarantee of first priority.

## Scope that matters

- The objective is a **sum of squared** tropical distances, not an unsquared Fermat–Weber objective.
- Candidate means range over the whole ambient symmetric projective space, so the conclusion also holds when candidates are restricted to ultrametrics or the larger tree space.
- The open **input** neighborhood is relative to fixed strict ultrametric topology cells. Arbitrary nonclock perturbations are not covered.
- All coordinates are off-diagonal. The zero array represents the projective star class; a positive constant gives a positive star tree metric.
- The indexed sample contains `M` observations, not `M` distinct trees. Both cherry orders are retained, and their weights/branches can vary separately.
- The population theorem assumes actual label-exchangeability of the law, and does not require a fixed shape or a prescribed height distribution. Its linear margin requires positive nonstar mass.
- The results give robust finite-sample existence and a complete exchangeable population class, not a classification of all sticky distributions or optimal sample sizes.

## Paper and matching formal draft

`docs/paper.tex` and `docs/paper.pdf` contain the complete proof and source discussion. The Lean modules are:

| Module | Contents |
| --- | --- |
| `StickyStar.Defs` | Actual finite extrema, tropical distance, weighted objective, and explicit coefficient error |
| `StickyStar.Finite` | Attainment, projective zero criterion, and ordered-triple sum identities |
| `StickyStar.Triangles` | Triangle regrouping and ambient coercivity |
| `StickyStar.Gap` | Actual squared-distance support, robust global inequality, uniqueness, and approximate-mean error |
| `StickyStar.Construction` | Explicit heights, distinct intermediate levels, ultrametric coordinates, extrema, and all-`n` mean theorem |
| `StickyStar.Orbit` | Extreme triple for every nonstar ultrametric; actual permutation transitivity, ordered-triple count, cyclic identity, orbit double sum, and global orbit gap |
| `StickyStar.Population` | Measurability, moment domination, actual measure-preserving averaging, population gap, nonstar-mass criterion, all-star degeneracy, uniqueness, and approximate error |

The **38-target** independent Challenge and Solution repeat the definitions and use identical theorem signatures. No desired subgradient condition, invariant objective average, or coercivity conclusion is assumed. The paper's finite robustness condition is exactly the formal condition `coefficientError < 1/3`; the population margin is exactly `meanRange/(3*card Frame)` with ordered frames. `Exchangeable` means that each concrete relabeling is measure-preserving.

Classical graph realization from strict ultrametric heights, projective normalization of a probability law, elementary openness of strict continuous inequalities, and operation counts remain explained background interpretations. The count of ordered triples, orbit averaging, finite-moment integrability, and the population bridge are now actual proof scripts. The draft uses Lean/Mathlib `v4.37.0-rc1`.

## Reproduction and evidence

```sh
python3 checks/verify.py
python3 checks/verify_exchangeable.py
python3 lean/scripts/sync_submission.py
python3 checks/source_audit.py
python3 checks/package_submission.py --check
```

The exact-rational checker passed on **420 constructed trees**, **756 exhaustive three-level candidate arrays**, **175 additional rational arrays**, and **40 perturbed families**, checking **971 actual objectives**. It independently recomputes distances, cyclic sums, support inequalities, the robustness margin, and the approximate-solution estimate. Negative controls show that dropping the complete triple design or heavily overweighting one sample can destroy star optimality. See `checks/results.json`.

The added checker passed on **90 arbitrary ultrametrics**, including **24 with no complete root outgroup**; **1,159 orbit objectives**; **62,616 actual relabeled distances**; **55,680 individual squared supports**; and **56 exchangeable mixtures plus 56 all-star objectives**. Negative controls show that a nonexchangeable point mass has a nonstar mean, and that an exchangeable nonultrametric orbit can violate the linear margin. See `checks/exchangeable-results.json`. These finite checks complement the universal proofs and do not establish novelty.

The submission archive, metadata, and future verification commands are described in `SUBMISSION.md`. Static checks are distinct from Lean elaboration and kernel checking. No compilation is needed for this draft stage and none was performed.

## Remaining questions

Optimal constants and sample sizes; necessary and sufficient criteria for arbitrary samples; partially resolved mean strata; nonclock input perturbations; nonexchangeable biological laws; and rates of finite-sample stickiness remain open. The exchangeable finite-second-moment population class is now covered. A general optimizer and generic polytope-norm uniqueness theory are prior work rather than claims of this package.
