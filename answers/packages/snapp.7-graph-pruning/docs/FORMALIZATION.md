# Proof scope

[The paper](paper.pdf) studies unlinked biallelic markers with continuous migration, recurrent mutation, directional selection, drift and admixture. [The map](theorem-map.tsv) gives the proof and the corresponding exported statement for each numbered result. [The dependencies](paper_routes.tsv) refer to numbered results cited in proofs. Explanatory calculations between results derive the hypotheses for the biological model.

## Graph calculation

[The local identities](../lean/GraphPruning/Generator.lean) integrate one or two Bernoulli inputs. [The message pass](../lean/GraphPruning/Pass.lean) and [forest proof](../lean/GraphPruning/Forest.lean) handle every finite ordered gate graph with optional observations. The fixed vertex indexing makes each retained parent older. Eliminating a vertex pairs assignments that differ only in its bit. Multiplying by evidence on detached parents partitions the original sum. The proof uses no independence between the observed bits.

[The family sums](../lean/GraphPruning/Births.lean) and [limits](../lean/GraphPruning/Limits.lean) give a geometric moment, overflow bounds and the countable change of measure. The continuous-time graph construction, localization for duality, coupling to a Yule process, pruning cost and rejection experiments are arguments in the paper.

## Count calculation

[The block identities](../lean/GraphPruning/Moments.lean) differentiate specified labelled probabilities and account for resets, migration, mergers and both signs of selection. [Routing](../lean/GraphPruning/Routing.lean) proves normalization, pulse expansion and order preservation. A count observation multiplies a labelled probability by a product of binomial coefficients.

[Comparison](../lean/GraphPruning/Comparison.lean) assumes a finite derivative inequality and a nonnegative matrix. [The exponential bound](../lean/GraphPruning/Ceiling.lean) gives a rational lower certificate. [Aggregation](../lean/GraphPruning/Survival.lean) proves the event summation identity and propagates matrix intertwining through the certificate. The paper assembles the population rows, obtains the derivative inequality from the diffusion, proves the concrete intertwining identity and bounds survival loss by a coupling and a clock calculation. Labelled matrix row sums can exceed the clock rate.

[Conditioning](../lean/GraphPruning/Condition.lean) uses only lower masses, true normalization and positive retention. [Precision](../lean/GraphPruning/Precision.lean) bounds which indices can still be increased after a failed relative test and propagates multiplicative posterior bounds. The exact support criterion, execution of the adaptive rule and polynomial bit costs are proved in the paper. Scope is a fixed rational schedule or finite list. The Python implementation has separate [tests](../checks/verify_counts.py).

## Reproduction

The [Challenge](../lean/palomar/GraphPruning/Challenge.lean) imports definitions. The [Solution](../lean/palomar/GraphPruning/Solution.lean) uses the proofs in the library. The [audit](../lean/scripts/Audit.lean) checks every declaration of the library and Solution against the permitted axioms and supplies the dependency data for [local checks](../SUBMISSION.md).
