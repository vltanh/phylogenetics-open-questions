# Proof guide

The [numbered manuscript statements](paper.tex) are indexed by [theorem-map.tsv](theorem-map.tsv). The first columns identify the statement and proof module. The remaining columns identify the proof declaration and its exported Challenge statement. All local proof names below are in `CommonLevelOne`.

## Objects and graph interpretation

[Defs](../lean/CommonLevelOne/Defs.lean) defines finite binary trees and recursive block expressions. `Network.Valid` requires complete duplicate-free port lists in both frames, valid children and disjoint child labels. An assignment maps switch names to Boolean values. The branch with a true bit selects the second frame. Tree substitution is `Tree.bind`, and `Network.realize` selects and substitutes recursively. Repeated switch names link choices. Independent input graphs have disjoint names.

[GallDefs](../lean/CommonLevelOne/GallDefs.lean) describes two lists of attachments and a bottom port. The optional join handles an empty side and suppression. [Gall](../lean/CommonLevelOne/Gall.lean) proves leaf permutation, commutation of substitution with the switched side expressions and validity of the resulting block. Either list may be empty. The paper derives these lists from the rooted graph, accounts for ordinary forks, and uses the source switching criterion.

## The cluster algorithm

* [ClusterDefs](../lean/CommonLevelOne/ClusterDefs.lean) defines label-fixing unordered isomorphism, clusters, marks, faithful atom tables, candidate pairs and signed edges. The cluster table records the switch of the fork supplying a cluster, with a distinguished fixed bit for leaves.
* [Topology](../lean/CommonLevelOne/Topology.lean) proves `Tree.iso_clades` by recovering the root partition and recursing on corresponding sides. [Intervals](../lean/CommonLevelOne/Intervals.lean) proves consecutiveness in leaf order and the exact interval and cardinality criterion.
* [Clusters](../lean/CommonLevelOne/Clusters.lean) gives the origin of substituted clusters. `Network.mark_local` compares arbitrary assignments agreeing at the mark. `Network.covered` proves that the candidates from the extreme assignments are exactly the possible clusters. `Network.table` evaluates the literal from the extreme membership bits. `Network.encode` yields a faithful table. `common_clusters` identifies isomorphism across the family with satisfaction on candidate pairs.
* [Main](../lean/CommonLevelOne/Main.lean) compares affine bits and proves the signed-walk obstruction. It also verifies restriction evaluation on realized trees, query validity, the first separating block, state comparisons, the active-coordinate characterization and `common_triples_iff`. The latter concerns equality of tagged readouts. The full-triple interpretation is given in the paper. The cluster algorithm proves topology equality directly.

## Solutions, counts and costs

[ComponentDefs](../lean/CommonLevelOne/ComponentDefs.lean) and [Components](../lean/CommonLevelOne/Components.lean) express connectivity by signed walks. A representative is chosen from each reachable set, preferring the distinguished vertex. The proof of `feasible_iff_balanced` constructs a solution from walk parities. `flip_feasible` and `flip_complete` characterize every solution. `readout_count` uses a bijection from flips on visible free components, and `minimum_cost` minimizes a finite sum of rational costs over component choices.

[Consequences](../lean/CommonLevelOne/Consequences.lean) specializes these results to common displayed trees. `distinct_common_count` counts attainable reference cluster predicates for a feasible instance with a finite switch type. The isomorphism criterion ensures that each predicate denotes exactly one labelled topology. `least_cost` minimizes cost over successful assignments, including invisible switches. It permits signed costs.

## Independent projections

[FaceDefs](../lean/CommonLevelOne/FaceDefs.lean) defines `Shared` using an independent witness for each other input, and `Projection` by requiring that each individual reference bit value occurs among successful assignments. The encoded support of a switch comprises the clusters whose indicator uses it. `ConnectedChanges` says that any predicate constant across crossing pairs in that support is constant on the whole support. `GallClades` expresses the side bounds of the manuscript in terms of last-port labels, total side labels and sink-child labels.

[Faces](../lean/CommonLevelOne/Faces.lean) proves laminarity and the common-variable property for possible crossing clusters. `gall_connected` derives connected changes from the bounds. `share_projection` transfers coordinatewise choices to one target. `shared_face` and `gall_face` give the equivalence for a nonempty shared family. These results require independent choices between networks. The paper derives the support bounds from the actual gall sides and constructs the output graph by resolving forced galls.

## Verification boundary

The graph parser, decomposition into cycles, derivation of the side bounds, traversal and sorting implementation, runtime and output-graph construction are outside the Lean declarations. The [graph checks](../checks/verify.py) compare both solvers with exhaustive switchings on finite instances, including the paper's cost example. The [audit](../lean/scripts/Audit.lean) checks the project declarations and emits the dependencies compared with [paper_routes.tsv](paper_routes.tsv). The [local instructions](../SUBMISSION.md) cover the package checks and independent kernel replay.
