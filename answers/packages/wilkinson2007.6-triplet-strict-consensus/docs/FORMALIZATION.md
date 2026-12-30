# Guide to the proofs

The [manuscript](paper.pdf), [target map](theorem-map.tsv) and [dependency table](paper_routes.tsv) use the same result labels. The library is [TripletStar](../lean/TripletStar.lean).

## Score model

[Defs](../lean/TripletStar/Defs.lean) permits empty binary branches and enforces disjoint child leaf masks. [Display](../lean/TripletStar/Display.lean) proves that a displayed triple has a unique hit and reads its separating cluster. [WeightedDefs](../lean/TripletStar/WeightedDefs.lean) describes an unresolved candidate by its refinement and retained clusters. The proof compares arbitrary such candidates. The correspondence between these presentations and phylogenetic graphs is explained in the paper.

## Three voters

[WeightedCertificate](../lean/TripletStar/WeightedCertificate.lean) checks the split budgets and possible splits at near equality. [WeightedBound](../lean/TripletStar/WeightedBound.lean) propagates those conditions into both children. On the first three inputs, every competing topology has at most 15 votes of total coordinate excess above five. [Weighted](../lean/TripletStar/Weighted.lean) bounds its weighted score by the highest voter score. [Criterion](../lean/TripletStar/Criterion.lean) derives the exact threshold, including at equality. [Profiles](../lean/TripletStar/Profiles.lean) maximizes the margin at fixed input size and concatenates witnesses to realize all sizes from three onward.

## Lower bounds and ties

[Small](../lean/TripletStar/Small.lean) uses outgroup coordinates for two voters on arbitrary common taxon sets. For three voters on at most five labels, relabel the unsupported resolution as `01|2` and a majority choice as `12|0`, with the first two voters in that majority. This symmetry reduction is in the paper. [FiveCertificate](../lean/TripletStar/FiveCertificate.lean) checks the rows of packed display codes. [Packing](../lean/TripletStar/Packing.lean) proves inclusion of every valid binary tree, agreement by digit intersection and the pruning bound. [Tied](../lean/TripletStar/Tied.lean) gives the tied violating optimum on five taxa.

## Caterpillar example

[Certificate](../lean/TripletStar/Certificate.lean) checks the exclusion bounds. [Main](../lean/TripletStar/Main.lean) and [Topology](../lean/TripletStar/Topology.lean) force the maximizing topology. [Contractions](../lean/TripletStar/Contractions.lean) treats arbitrary retained predicates. [Replication](../lean/TripletStar/Replication.lean) and [Witness](../lean/TripletStar/Witness.lean) give exact replication and the sharp perturbation threshold.

## Independent computations

[verify.py](../checks/verify.py) checks the input weights, split inequalities and complete contraction score table. [verify_nonbinary.py](../checks/verify_nonbinary.py) generates rooted trees directly by set partitions. [verify_profiles.py](../checks/verify_profiles.py) tests the small-label bound without normalizing the outgroups, reconstructs the code rows and split budgets, and checks the classification on competing topologies, boundary examples and profiles of varying sizes. Bounds for unbounded multiplicities use the Lean inequalities.
