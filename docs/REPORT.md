# Mixing times in Lean

## The probability experiment

The [Challenge](../lean/palomar/NNISPRGap/Challenge.lean) defines a Jukes–Cantor increment on the Klein four-group. A topology reads each edge increment on a specified side of the corresponding split. The finite sum over assignments giving the observed relative word defines its site law. The probability of a change at time $t$ is $3(1-\exp(-4t/3))/4$. The product of sitewise mixture probabilities gives the sampling law. Fitting uses either the maximum over the closed change cube or the integral over a probability measure on that cube.

The [Solution](../lean/palomar/NNISPRGap/Solution.lean) draws its proofs from a library independent of the Challenge. The event `fitting` requires the mixing bounds for the profile and integrated weights simultaneously. Its failure probability is bounded for each fixed prior of full support and all sufficiently large samples. The sample threshold can depend on the prior. For the uniform cube measure, the bound holds throughout the joint regime of Theorem A.

## From witnesses to mixing

The condition `separated` includes stochasticity and stationarity for the heat bath and the Metropolis chain. Uniform proposals use the same reattachment blocks as the heat bath with constant weights. From every starting tree the total variation distance is at most $1/8$ at the respective cubic and quartic times. For the lower bound it suffices that a stationary kernel can leave the trap only through its specified boundary. The distance from stationarity at the trap is at least $1/2$ through time $\exp(Ns\log(1/s)/16)$.

In `five_taxa`, the rows of the topology table are pairs of disjoint cherries. The definition `explicitFive` fixes the reports, component lengths, split labels, cuts and trap boundary. The theorem constructs the witnesses using `five_geometry`. Neither a likelihood gap nor a promise of rapid mixing enters the hypotheses.

For general $n$, `Construction` specifies relative site maps with realizations and isolated individual changes, the mixture coefficients, cut blocks and the local geometry. Its edit witnesses give cuts, retained edges or projections and a feasible reassignment of short coordinates. The formal proof converts those witnesses to log-weight inequalities. The comb construction, including Lemma 8 on the missing clade, the classification of interchange neighbors and the interpretation of blocks as SPR cuts, is proved in the article. The article relates relative words to ordinary alignments, the profile to the supremum over finite positive lengths and the uniform cube law to exponential lengths.

## Verification

The [proof guide](../CLAIM_MAP.md) connects the article to declarations. The [paper routes](paper_routes.tsv) and [dependency comparison](route_differences.tsv) explain which arguments take local estimates as inputs and where the application supplies them. The library audit allows only `propext`, `Classical.choice` and `Quot.sound`. The [package guide](../README.md) gives archive, Comparator, Nanoda, verified Con-Ron and module replay commands.
