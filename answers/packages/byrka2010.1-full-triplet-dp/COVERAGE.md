# Mathematical and formal scope

The [proof map](docs/theorem-map.tsv) relates each numbered result to its Lean declarations and Challenge exports.

* [Counting](lean/FullTripletDP/Counting.lean) partitions the direct count into one resolution per triple and an excess. [Certificates](lean/FullTripletDP/Certificates.lean) checks degrees, acyclicity, switchings and coefficients on the literal probes by kernel reduction. [Block definitions](lean/FullTripletDP/ChainDefs.lean) read their multiplicities directly from these probe computations.
* [Folding](lean/FullTripletDP/Fold.lean), [exchange](lean/FullTripletDP/Exchange.lean), [comparison](lean/FullTripletDP/Comparison.lean) and [settlement](lean/FullTripletDP/Settlement.lean) transform arbitrary represented blocks. A largest bridge child moves to the sink. The gain from splitting the other children pays for their lost excesses. [Optimality](lean/FullTripletDP/Optimality.lean) realizes a maximizing chain and forces the child multiset of any optimal block.
* [Averaging](lean/FullTripletDP/Averaging.lean) uses label permutations on ordered injections of three positions. The two orders of a cherry have the same display indicator. The full-score identity is supplied by the network count. [Upper envelopes](lean/FullTripletDP/Sweep.lean) gives the integer choice of the last arm, the envelope objective, slope ordering and both line deletion tests.
* [Deletion](lean/FullTripletDP/Deletion.lean), [limits](lean/FullTripletDP/Limit.lean) and [real scaling](lean/FullTripletDP/Continuous.lean) identify the least cubic upper bound. [Stationarity](lean/FullTripletDP/Stationary.lean) and [sharpness](lean/FullTripletDP/Sharp.lean) prove the quartic certificate, the equality case, the sextic elimination and the isolated limiting fraction.
* [Optimization](lean/FullTripletDP/Optimization.lean) gives side recursions and the general optimum over finite families of smaller-child recipes. [Bounds](lean/FullTripletDP/Bounds.lean) gives the state and transition inequalities. Applying this result at a fixed positive level requires the corresponding complete generator catalogue.

## Graph interpretation

Lean starts from the generator representation. [Section 2](docs/paper.pdf) explains the correspondence with arbitrary binary network graphs using the cited decomposition. It proves the display interpretation of the probe counts by restricting switchings to the selected exits. The correspondence, the graph reconstruction, the deterministic conditional-labeling code and the amortized implementation costs are outside the Lean model.

The independent [graph checks](checks/verify.py) instantiate literal directed graphs, enumerate their supported triplets, compute biconnected components and compare the results with the formulas. They test the implementation on finite examples. The Lean results for the generator representation hold without a bound on the number of leaves.
