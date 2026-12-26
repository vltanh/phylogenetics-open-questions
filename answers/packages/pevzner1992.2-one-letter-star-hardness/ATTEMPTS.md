# Screening and construction record

## Selected: `pevzner1992.2`

This 1992 question has a concrete guide optimization objective and a natural graph-factor obstruction. A source check found that general ℓ-star intractability was already stated in academic notes, while balanced families supplied the desired approximation guarantee. We therefore selected a restricted-model strengthening and exact reduction, with explicit prior attribution.

The initial construction used an empty hub row and graph-letter distances one or two. Its baseline threshold encoded clique factors, but a complete proof had to compare every alternative center, not merely optimize a prescribed hub. We replaced it with **all one-letter rows** and three positive costs `D,D+1,D+2`. The one-unit discount on all hub distances forces the hub globally. The identity

`(N−r+1)(N−1)−(r−1) = N(N−r)`

gives a quantitative gap against every other center. No empty-string permission or center constraint is needed. A final review lowered `D≥3` to `D≥2`: equality in the substitution-versus-two-gaps bound preserves optimality. The published package therefore includes fixed costs `{2,3,4}`.

The construction was strengthened from a zero-threshold reduction to an equivalence at **every integer additive threshold**, together with existence of optima and characterization of all optimal centers/partitions. The metric ratio can be made arbitrarily close to one by increasing the fixed offset `D`.

## Other candidates screened

- `gramm2003-consensus.4`, closest strings under edit distance: later primary papers use varying terminology and parameters. No fresh hardness result was established in this screening, and no unsupported claim that the original question is newly solved was made.
- `gramm2003-consensus.27`, parameterization of SP alignment by cost: the direct band/distance-budget route looks close to standard observations. A useful normalized-parameter result would require additional work. We did not package a generic bounded-budget argument as a new contribution.
- Previously investigated Ukkonen/general edit-distance and indel-LP directions, as well as `kececioglu1993.5`, were explicitly excluded to avoid duplicating prior PRs.

## What remains open here

The growing-alphabet scoring table is essential to the present encoding. Fixed biological alphabets or one fixed scoring table need a different construction. The exact excess relation does not yield a multiplicative hardness-of-approximation result because its baseline is quadratic and its variable excess is only linear for fixed `ℓ`. The package makes no such claim.

Compilation, kernel verification, human review, and exhaustive novelty checking remain pending. The finite reduction is fully represented by proof scripts; the classical clique-factor NP-hardness theorem and machine-time complexity analysis are cited background outside the Lean scope.
