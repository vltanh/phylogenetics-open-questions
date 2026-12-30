# Model and proof scope

For the [simple network question](https://doi.org/10.1007/s00453-009-9333-0), the requests are positive, dense and individually witnessed. A fitted table can allow many switchings. Displaying a whole binary tree requires one choice of parents for all of its clades. [Van Iersel and Kelk](https://doi.org/10.1016/j.jtbi.2010.10.032) prove equality of the optimum costs for binary pairs. The [graph proof](../lean/SimpleTriplets/Simplicity.lean) uses the actual network model with binary degrees, injective labels, switches and reduced blobs. It bounds both sides of any internal bridge, even when the bridge head lies inside a blob.

## Reduction

The [cost interface](../lean/SimpleTriplets/ReductionDefs.lean) indexes the cost by the leaf subset. Its hypotheses are mathematical inputs from Section 2 of the paper. The restriction, cherry, insertion and pruning rules govern smaller sets. Splitting and grafting use [common clade additivity](https://doi.org/10.1080/10635150500431197). The minimum for fitting triplets uses the published equality of optima and the reduction of blocks with few exits.

In [Transfer](../lean/SimpleTriplets/Transfer.lean), `bounded_overhead`, `simultaneous_thresholds` and `exact_reduction` take `CostLaws` and `Optima` as hypotheses. The [verified targets](../lean/palomar/SimpleTriplets/Challenge.lean) make these dependencies explicit. The existence of a cost function satisfying these laws for the graph model is a paper argument. The proof of `every_witness_simple` is independent of all cost hypotheses.

## Hidden sources

The [local word check](../lean/SimpleTriplets/Local.lean) uses the outgroup remaining after each deletion from a quartet. The paper identifies the words with the binary tree shapes. The [distance](../lean/SimpleTriplets/Distance.lean) and [propagation](../lean/SimpleTriplets/Links.lean) proofs operate on the actual union of tree profiles. A disputed triple is counted once even though it carries several calls. The four-label compatibility argument, parity traversal, enumeration of explanations and time analysis are given in the paper.

The [witness constructor](../checks/witness.py) retains the parent choices for each source tree. It checks them by evaluating the switched trees and independently checks that no internal edge of a prime witness is a bridge. The implementations use cached subsets and finite sets of integer labels. The paper's polynomial overhead uses indexed labels.
