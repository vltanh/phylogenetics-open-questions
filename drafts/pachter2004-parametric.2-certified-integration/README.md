# Exact MAP-cone integration contains counting linear extensions

**Result status: Partial.** The restricted single-global-MAP model is addressed; soft posterior integration and the wider Bayesian integration programme remain open.

This package addresses catalogue question **pachter2004-parametric.2** with an exact-computation barrier and a distribution-free rank formula for a concrete normalized graphical-model family.

**Status:** source-reviewed, uncompiled Lean draft. No Lean compilation, kernel verification, Comparator/NanoDa run, human review, or Palomar submission is claimed.

## Source and selection

Pachter and Sturmfels, *Parametric inference for biological sequence analysis* (2004), Section 5, p. 16142, [DOI 10.1073/pnas.0406011101](https://doi.org/10.1073/pnas.0406011101). The catalogue asks:

> Use the tropical geometry of the companion paper for more refined analytical approaches to Bayesian integrals over parameters, beyond the Monte Carlo approximation of Proposition 7.

At selection time, the catalogue and repository contained no previous question-specific draft or PR for this target. It was selected after the earlier tropical packages were completed; this directory does not duplicate or alter them. The tractable target is an exact counting reduction for the **prior mass of the MAP event sampled in Proposition 7**. Its impact is a complexity barrier even when fixed-parameter MAP membership is easy, plus a sharp rare-cone example for the proposed direct sampling approach.

The source's equation (6) uses posterior notation, while Proposition 7 implements a zero-one normal-cone event. This package explicitly studies that decision-event prior mass. It does not claim to compute or prove hardness for the ordinary soft posterior integral, or for a parameter posterior reweighted by the evidence.

## Result

For a poset on `n` elements, let `E` contain its cover relations. Use `n` parameters `p_i ∈ (0,1)`, one uniform latent state for the baseline, and one for each comparison `(i,j) ∈ E`. There are `n` conditionally independent Bernoulli observations. The baseline uses success parameters `(p_1,…,p_n)`; rival `(i,j)` changes only observation slot `j` to parameter `p_i`.

At all-success evidence the scores, before the common latent-prior factor, are

\[
m_0(p)=\prod_kp_k,\qquad m_{ij}(p)=p_i\prod_{k\ne j}p_k.
\]

The model is normalized for every parameter point. All score monomials have common degree `n`, equal coefficients, and exponents in `{0,1,2}`. Cancelling a positive common product gives

\[
0\text{ is MAP}\iff p_i\le p_j\text{ for every }(i,j)\in E.
\]

For any exchangeable prior with almost surely distinct coordinates, all `n!` rank orders have equal probability. Consequently

\[
\Pr(0\text{ is MAP})=\frac{\#\{\text{linear extensions of the poset}\}}{n!}.
\]

Thus one exact integration call recovers the extension count by multiplication by `n!`. Exact single-cone prior mass is #P-hard; the scaled integer on this explicit family is #P-complete under polynomial-time Turing reductions. Dittmer–Pak's existing theorem transfers the hardness to graph-incidence posets of height two. The statistical DAG is a star, with growing latent cardinality and explicit parameter sharing.

A chain has only `n` explanations but MAP-region mass `1/n!`. With `N` independent prior draws, the probability of even one hit is at most `N/n!`. The number of Newton-polytope vertices alone therefore does not control relative accuracy or the chance of seeing a selected cone. This is not approximation hardness: additive Monte Carlo remains possible, and linear-extension counting admits classical randomized approximation methods.

## Novelty and credited background

The proposed contribution is the normalized one-slot-replacement model and its exact reduction to the specific MAP-cone integration objective. The formula `volume(order polytope) = e(P)/n!`, uniform random ranks, and #P-completeness of linear-extension counting are classical and expressly credited. No first-priority guarantee is asserted.

Close statistical prior work is expressly credited: Montúfar–Rauh (2016), Section 2, gives the extension-count volume formula for prescribed local-mode regions in a probability simplex; Dittmer–Pak (2020), Corollary 12, supplies counting hardness for that setting. Statistical mode-region integration hardness is therefore not a new claim. The restricted-family contribution here is the one-global-MAP-explanation realization in a normalized latent-Bernoulli model with independent cube parameters, common degree, bounded exponents, and one changed slot per rival.

Primary literature checked:

- Pachter–Sturmfels (2004), original Proposition 7 and companion tropical geometry paper.
- Stanley (1986), *Two poset polytopes*, [Corollary 4.2](https://math.mit.edu/~rstan/pubs/pubfiles/66.pdf).
- Brightwell–Winkler (1991), *Counting linear extensions*, [primary paper](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/BrightwellGraham/brightwelllinext.pdf).
- Montúfar–Rauh (2016), *Mode poset probability polytopes*, [primary paper](https://arxiv.org/abs/1503.00572), Section 2.
- Dittmer–Pak (2020), *Counting linear extensions of restricted posets*, [Theorems 1–2](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v27i4p48/pdf/).
- Borinsky–Sattelberger–Sturmfels–Telen (2023), *Bayesian integrals on toric varieties*, [paper](https://arxiv.org/pdf/2204.06414), which already develops tropical sampling and sector integration.
- Lin–Sturmfels–Xu (2009), *Marginal likelihood integrals for mixtures of independence models*, [paper](https://jmlr.org/papers/v10/lin09a.html).

The latter two papers preclude presenting generic sector decomposition, importance sampling, or sufficient-statistic enumeration as new contributions. Searches for MAP normal-cone mass combined with linear-extension counting did not locate this specific normalized realization.

## Paper and formal scope

- `docs/paper.tex`: complete manuscript with construction, proofs, source interpretation, complexity transfer, rare-cone family, and limitations.
- `lean/CertifiedIntegration/Defs.lean`: actual joint model, scores, posterior, rank extension set, and measure of the actual MAP event.
- `lean/CertifiedIntegration/Model.lean`: normalization/nonnegativity, degree and exponent bounds, exact monomial and MAP reduction, posterior, and tropical cost identities.
- `lean/CertifiedIntegration/Ranks.lean`: actual event-measure formula, scaled count recovery, prior independence, chain count/mass, and Bernoulli hit bound.
- `lean/palomar/CertifiedIntegration/`: independent Challenge/Solution, comparator configuration, formalization metadata.

The measure theorem assumes the standard **uniform-rank law** explicitly: every rank fiber is measurable and has mass `1/n!`; ranks agree almost surely with positive parameter comparisons. It then proves the mass of the actual model event. It does not define that mass as a counting quotient. The paper states the same interface and separately explains the classical exchangeability/no-ties argument that supplies it.

The library does not formalize probability constructions for arbitrary iid priors, the full convex-geometric definition of a normal cone, complexity classes, or bit/operation counting. These are credited background or consequences of the complete formal reduction. The independent-Bernoulli sampling formula is also background; its algebraic bound is a formal target. These boundaries are identical in the paper and metadata.

## Checks

```sh
python checks/verify.py
python lean/scripts/sync_submission.py
python checks/source_audit.py
```

The exact finite checks passed on **1,161 comparison presentations**, **134,940 rank/model cases**, and **136 normalized models with 14,171 joint entries**. They independently compare actual slot products with coordinate orders and an order-ideal counting recurrence. Additional cases cover chains, cycles, tied priors, nonexchangeable supports, and a losing baseline whose genuine soft posterior is positive. `checks/results.json` records the output.

Static signature/definition checks are separate from Lean elaboration. The library and Solution have no proof holes or added axioms; only the standalone Challenge contains the intended target holes. The pinned version is Lean/Mathlib `v4.37.0-rc1`.

## Remaining work

The exact reduction applies with growing parameter dimension and latent cardinality. It does not settle fixed-dimensional integration, fixed-state pair-HMM alignment models, certified general-purpose tropical quadrature, or soft-posterior integrals. Exact algorithms may exploit bounded comparison width or other tractable poset structure, but the usual ideal dynamic program is not claimed as a new algorithm here. Kernel review and independent human/novelty review remain pending.
