# Confidence regions for Neyman’s three-species model

Neyman asked how to use five equality-pattern counts to give a confidence region for the outgroup, the divergence-time ratio, the substitution rate, and the unknown number of states. He also proposed checking whether the two discordant counts differ significantly. The model takes independent sites, symmetric substitutions among a common finite alphabet, three contemporaneous tips, and two distinct split times. Its oldest split fixes the time unit. [Neyman, Model 1, p. 20](https://doi.org/10.1016/B978-0-12-307550-5.50005-8)

The sister pair has strictly higher match probability than either cross pair. Given these matches, the all-three-equal probability is strictly decreasing in the reciprocal state count. One scalar inversion recovers the whole population parameter. The manuscript also characterizes the image, the star and coincident-sister boundaries, and the infinite-alphabet limit. [Paper](docs/paper.pdf) · [LaTeX](docs/paper.tex)

A joint confidence region comes from pulling a multinomial confidence sequence back through the five-cell law. It covers all four parameters simultaneously at every sample size, including data-dependent stopping times. For rational inputs the membership check uses rational arithmetic and the strict interior parameter domain. Exact real quantifier elimination characterizes the state-count projection by finitely many integer intervals, of which one may be unbounded. The separate fixed-sample discordance test uses a fair binomial law conditional on the pooled count. [Multinomial confidence sequences](https://arxiv.org/abs/2011.03567)

The example counts (120, 348, 108, 108, 340) retain four states and the first outgroup at the displayed fidelities. Both other outgroups are excluded by an exact likelihood upper bound over their entire parameter spaces. Their conditional test gives a two-sided p-value of 1.747 × 10⁻³⁰.

## Reproduction

Run `python3 checks/verify.py` from this directory. The checks compare 24 parameter settings with a state-labelled transition calculation, verify the conditional type-I bound at 75 settings, and sum all first-crossing probabilities through eleven sites under three finite alphabets. The code emits, but does not execute, a Wolfram Language elimination query for the complete state-count projection. [Code](checks/triplet.py) · [Checks](checks/verify.py)

The pinned build, standard-axiom audit, and Comparator passed for all 23 Lean targets with Lean, NanoDa and verified con-ron. Lean covers the finite-horizon coverage bound, exact population inversion, stable parameter recovery, alphabet-interval existence, conditional count distribution, and test consistency. The manuscript derives the countable all-time extension and gives the effective real elimination procedure. [Lean project](lean/TripletRegion/Main.lean) · [Metadata](lean/palomar/TripletRegion/formalization.yaml)
