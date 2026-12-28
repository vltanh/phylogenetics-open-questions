# Coordinating review

Review date: 29 November 2026. **Status: Claimed**, for the precise
MSC–Yule defining-integral version of published Lily-Q stated in the paper.

## Model and source review

The coordinator and a separate research agent checked the published 2021
Appendix 1.1: independent waiting rates `4 beta`, `3 beta`, `2 beta`, and
equal weighting of the two balanced-tree rankings. The empirical prior
rate is topology-shape dependent. Both the natural age-recipe denominator
and the repeated-index displayed denominator are covered. Fifteen rooted
quartets contribute to three unrooted groups, with five rootings per group.

The paper's defining MSC–Yule integral is the model being analyzed.
Inconsistent expanded factors in a typeset table are not silently adopted
as a different probability model. An uninspected released software binary
is not being certified by this package.

The rate-unit check is explicit: with pair-coalescence rate one, the
per-lineage spectral rate is `nu = alpha*theta/2`. Thus `theta=0.003` and
`alpha=4/3` give `nu=0.002`. Pairwise age estimates divide the negative
log-correlation by `2*nu`.

## Analytic argument

Among the 64 total-zero quartet characters, three correspond to the first
cherry and 60 are other nontrivial characters. Before each of the first
two speciation events, every non-cherry character retains at least two
active charges. The resulting two-phase bound gives the density remainder
`192*(beta/nu)^2`; the logarithmic remainder is at most
`512*(beta/nu)^2` in the stated neighborhood.

The wrong topology has a slow-tip cherry with a fixed positive pair
correlation. Every cherry available to either other topology contains a
fast tip. The empirical beta comparisons give a strict limiting score
gap once the stated terminal-rate threshold holds. Continuity allows beta
to be estimated from the same alignment. A finite grouped-posterior bound
then makes the total mass of all ten rootings outside the wrong unrooted
group tend to zero. Comparing a single best root without controlling the
grouped denominator would have been insufficient; that gap is addressed.

## Independently reviewed moderate witness

The coordinator inspected and reran `checks/certify.py`. Every asserted
bound uses outward rational intervals on a 192-bit dyadic grid.
Exponentials use alternating Taylor bounds; logarithms use the positive
atanh series with an explicit geometric tail. A triangular exponential
solve supplies the true MSC coefficients independently of a numerical
matrix-exponential library.

The witness has true split `ab|cd`, root age 1, cherry age 1/2,
pair-coalescence rate 1, and matched true/inference spectral rate `1/500`.
Only the pendant rates of nonsister tips `a,c` change, by a factor of 21.
The added spectral duration is `R=1/50`. For both empirical-prior formulas,
one rooting of the wrong split `ac|bd` beats every rooting of either other
split by a certified gap greater than `1/250`. The approximate gap centers
are 0.00541722 and 0.00553133; these decimal displays are not used in the
asserted inequalities. All true and candidate probabilities have positive
certified lower bounds.

## Formal boundary

The Lean targets prove finite character identities, bounds for literal
two-phase race expressions, logarithmic errors, empirical-beta inequalities,
score separation, continuity with estimated parameters, and grouped
posterior concentration. Identifying the continuation values as actual
discounted MSC character expectations, constructing the stochastic model,
and applying the strong law to the sequence data remain explicit standard
inputs/derivations. In particular, the conditional certificate premises
are not described as a fully formalized stochastic genealogy construction.

Pinned Mathlib APIs were inspected, and an independent research agent
reviewed the source-model correspondence. **Lean was not compiled or
kernel-verified.** No executed axiom audit, Comparator/NanoDa run, external
Palomar submission, merge, or specialist endorsement is claimed.
