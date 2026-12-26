# Proof correspondence

The [manuscript](paper.pdf), [TeX source](paper.tex) and [proof references](paper_routes.tsv) describe an unrooted binary tree. The Lean statements use rational metrics and identify an unrooted topology with its complete displayed quartet relation.

## Representation

[Defs](../lean/ThresholdCutoff/Defs.lean) defines pair thresholds, local distortion, quartet width, the four-point comparison, first observed width and the normalized constraints (3). A quartet record can hold arbitrary labels. [Model](../lean/ThresholdCutoff/Model.lean) requires distinct labels in `Input` and `Display`. The input includes all minimizing pairings under ties. Displayed pairings are strict minima. On a symmetric dissimilarity, the ordered representations of a quartet give the same width.

[GeometryDefs](../lean/ThresholdCutoff/GeometryDefs.lean) encodes an edge by a Boolean side assignment. The distance sums weights of separating cuts. `Compatible` rules out contradictory two-against-two separations. `BinaryCuts` supplies a separating cut on every quartet. `Heavy` requires each cut separating two pairs to have weight strictly greater than $2\delta$. [Geometry](../lean/ThresholdCutoff/Geometry.lean) derives the four-point inequality and strict quartet margins from the cuts and weights.

The theorem `joint_recovery` takes geometric inputs from a weighted binary tree.

- The cut family comes from the edges of the true tree, oriented as needed. In `Around`, branch colors at an internal edge $k$ are surjective. The central cut groups colors $0,1$ against $2,3$. Every branch has its own cut, and every other cut is constant outside one branch.
- Every quartet taking one leaf per branch has true width at least the supplied depth. The paper chooses an edge attaining the maximum of the minimum witness diameters.
- A `Certificate D D depth` supplies a recursive cherry insertion order with displayed splits of true width at most the supplied depth. The manuscript constructs this order by nearest representatives, a common tie order and cherry deletion. Together with the wide edge, it certifies the extremal width.

## Theorem 1

[Inference](../lean/ThresholdCutoff/Inference.lean) proves soundness and monotonicity of the dyadic rules. [Cherry](../lean/ThresholdCutoff/Cherry.lean) derives complete closure by inserting a new leaf next to its sibling. The base case permits at most three leaves. A nonempty sequence with sound input begins on exactly three, since the first step requires three distinct old leaves. A sound and complete closure equals the full displayed relation.

[Exchange](../lean/ThresholdCutoff/Exchange.lean) replaces the central cut by the pairing of colors $0,2$ against $1,3$. The result is compatible and binary, preserves every displayed split below the barrier and changes a quartet across all branches. [Cliques](../lean/ThresholdCutoff/Cliques.lean) proves that every quartet at a given width belongs to a maximal clique. Its `family_lower` and `maximal_cutoff` prove necessity and sufficiency for determination, testing competitors by their symmetric four-point matrices. The NNI competitor is itself a positive weighted binary cut system. [Base](../lean/ThresholdCutoff/Base.lean) includes the abstract implication `exact_cutoff` for monotone determination predicates.

## Theorem 2

[Widths](../lean/ThresholdCutoff/Widths.lean) handles the finite observed thresholds, and [Perturb](../lean/ThresholdCutoff/Perturb.lean) combines the strict error comparison of [Base](../lean/ThresholdCutoff/Base.lean) with the short-distance hypothesis. [Barrier](../lean/ThresholdCutoff/Barrier.lean) proves directly by induction on derivations that a sound closure cannot span a missing branch partition below the barrier. [Recovery](../lean/ThresholdCutoff/Recovery.lean) gives exact closure for the undistorted metric. Under distortion, `noisy_recovery` proves existence of the first observed width at which closure is complete or conflicting. It proves that the result is complete, conflict-free, equal to the true displayed relation and within the error interval.

## Theorem 3

[Base](../lean/ThresholdCutoff/Base.lean) normalizes strict positive margins, proves the oracle and fitted graph containments and bounds true distances. [Graph](../lean/ThresholdCutoff/Graph.lean) gives a simplicial vertex in every nonempty induced subgraph, a diagonal bound for a cycle and the observed-width obstruction `fill_lower`. Its `least_completion` minimizes the feasible width among observed values with floor $q_*$ on a prescribed path system. The assumption that every positive reweighting satisfies the symmetric four-point inequalities follows from `compatible_metric` for tree cuts.

[Cliques](../lean/ThresholdCutoff/Cliques.lean) proves that the maximal cliques of a symmetric supergraph of the correct complete input determine the topology. [Joint](../lean/ThresholdCutoff/Joint.lean) combines the observed threshold, cherry cutoff and completion. Every clique in every minimizing fit is also a clique at the enlarged true threshold. This gives the manuscript’s size bound by inclusion.

## Theorem 4

[Recovery](../lean/ThresholdCutoff/Recovery.lean) proves existence of the minimum observed width $c_*$ over cherry certificates, the upper bound by $D_*+\delta$ and the true diameter bound $D_*+2\delta$. Its `noisy_recovery` compares $c_*$ with the first successful closure width. The coherent subclass, its optimum $h_*$, the subset and tree dynamic programs, their complexity, the linear programming algorithm and numerical sharpness examples are manuscript arguments.

## Theorem 5

[BagDefs](../lean/ThresholdCutoff/BagDefs.lean) represents a completion by a symmetric threshold relation with a simplicial vertex in each nonempty induced subgraph. Every finite graph has such a threshold representation before imposing the elimination requirement, by giving its edges value zero and its nonedges value one. The predicate `Fits` requires inclusion of the observed graph and both resource limits on every clique. `BagCover` allows recursive cuts with no edge between the exclusive sides. A maximal clique may itself be a terminal bag. Separator parts may exceed the limits imposed on cliques.

[Bags](../lean/ThresholdCutoff/Bags.lean) proves `pooled_input` for arbitrary observations at every smaller width. The local reports must test all pair distances against the current width. The predicate `Affordable` decreases as the threshold grows. Given an affordable observation, `capped_search` supplies a largest affordable value and the success criterion for the pooled procedure under Theorem 2. If the first successful width exceeds that value, no affordable observed trial has complete closure. The targets `oracle_budget` and `exact_budget` prove the sufficient limits from the true metric and the exact capacity criterion for an observed threshold of a tree metric. The manuscript proves the elimination recurrence and its running time.

## Verification

The [Challenge](../lean/palomar/ThresholdCutoff/Challenge.lean) imports the mathematical definitions. The [Solution](../lean/palomar/ThresholdCutoff/Solution.lean) imports the [proof library](../lean/ThresholdCutoff/Main.lean). The [audit](../lean/scripts/Audit.lean) applies `collectAxioms` to every declaration of the library and Solution and checks the presence of every [Comparator target](../lean/palomar/ThresholdCutoff/comparator.json). It permits only `propext`, `Classical.choice` and `Quot.sound`. Local Comparator replay passed with Lean, NanoDa and verified Con-Ron.

The [finite tests](../checks/verify.py) compare cutoff determination with enumeration of binary topologies, perform a branch exchange, exercise unrestricted far distances, test elimination and the sharp examples, and check the coherent dynamic program against independent enumeration of successor choices. The budget tests compare the elimination recurrence with direct enumeration of allowed supergraphs, including an induced-subgraph test for chordality. They compare pooled and global calls under ties and test both capacity limits on the induced cycle.
