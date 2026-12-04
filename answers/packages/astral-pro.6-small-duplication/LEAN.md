# Draft Lean and Palomar status

The project pins Lean `v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Lean, Comparator and NanoDa compilation were deferred. The Challenge matches the six named statements in `SmallDuplication.Solution`. All six proofs are unfinished.

The graph layer defines the cost under any edge rooting, the minimizer predicate, speciation at triple LCAs and the anchor-LCA quartet classes. It uses one increasing ordering of each four-species set, so the union bound has the same \(2\binom n4\) multiplier as the paper. The candidate-set layer identifies exact unrooted binary species trees by their quartet systems. It makes the complete-matching-input guarantee of supplementary Algorithm 2 an explicit hypothesis.

`DLCoalLaws` states the probability laws for the concrete coupling in the paper. They include the no-birth single-copy property, Yule moments, the joint no-birth MSC quartet probabilities after loss, and the probability of a complete matching input. The draft has yet to construct these laws from the continuous-time DLCoal generators. Branch durations and coalescent lengths are supplied to the draft as their path values and neither are estimated. The measure is normalized under conditional nonempty sampling. The finite-sample statement takes the failure event over every possible minimizing tie choice, including choices depending on the whole input sample. The standalone archive contains the statement dependencies and the accompanying manuscript.

## Low-ILS supplement

The supplement adds six paired statements. They cover the conditioning inequality for complete sorting, the Poisson gap integral and its closed form, the common tie-independent lower margin and its moments, existence of a fast-coalescence region, and the two finite-sample failure bounds. `CalendarPaths` records strictly positive physical edge durations. `LowILSLaws` records the remaining continuous-time and combinatorial bridge obligations: the size-biased Poisson spine expectation, loss exposure, sorting risk, and the matching class on a loss-free identical locus tree. The upper and lower bounds retain the conditional nonempty option in the first theorem.

All twelve proof bodies in the revised Palomar Solution remain unfinished. Lean and Comparator execution were deferred.
