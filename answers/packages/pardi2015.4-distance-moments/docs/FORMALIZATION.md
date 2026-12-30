# Proof map for distance moments and Bayesian comparison

The [manuscript](paper.pdf) uses the names in [paper.tex](paper.tex). Each linked proof is in `DistanceMoments.Proof`. The [Challenge](../lean/palomar/DistanceMoments/Challenge.lean) and [Solution](../lean/palomar/DistanceMoments/Solution.lean) use the corresponding short name under `DistanceMomentsChallenge`. The [target list](theorem-map.tsv) records both qualified names. The [paper routes](paper_routes.tsv) give the direct references inside each proof.

| Paper label | Lean proof | Statement |
| --- | --- | --- |
| `lem:display` | [`paths`](../lean/DistanceMoments/Spanning.lean) | Retained paths exist for every switch. All qualifying path tables give the same matrices for any real costs. |
| `thm:responses` | [`cactus_responses`](../lean/DistanceMoments/Quartet.lean) | The zero switch and individual flips give an affine table. Each cycle admits a quartet that isolates its bit. |
| `cor:independent` | [`distinguish`](../lean/DistanceMoments/Recover.lean) | Pointwise linear independence of the responses and injectivity of the display map. |
| `thm:scan` | [`moment_scan`](../lean/DistanceMoments/Recover.lean) | Acceptance is equivalent to isolation. The probability and vector are oriented together, and the centered formula holds for every switch. |
| `thm:law` | [`display_law`](../lean/DistanceMoments/Matching.lean) | Across distinct finite bit types, the mean and quartet records determine expectations of every real test function and conversely. |
| `thm:fiber` | [`same_skeleton_length_fiber`](../lean/DistanceMoments/Fiber.lean) | On a common skeleton the exact fiber consists of matching hybrid choices with the same retention probabilities and length transfers. |
| `thm:network` | [`network`](../lean/DistanceMoments/Topology.lean) | On unrelated skeletons the exact fiber is labelled graph isomorphism with compatible choices, probabilities and transfers. |
| `prop:noise` | [`deconvolve`](../lean/DistanceMoments/Correction.lean) | For centered independent additive error, remove its projected moments and cross-covariance, including a possible nonzero third moment. |
| `prop:threshold` | [`threshold`](../lean/DistanceMoments/Grouping.lean) | Deterministic tolerances on the variance and determinant imply the correct pass decision under the displayed margins. |
| `prop:groups` | [`grouping`](../lean/DistanceMoments/Grouping.lean) | Under a margin on the projected cross-covariance, the comparison agrees with equality of the isolated switches. |
| `thm:stable` | [`stability`](../lean/DistanceMoments/Stability.lean) | The scan decision is eventually correct. At positive variance the estimates converge coordinatewise. |
| `cor:stablegroup` | [`stable_group`](../lean/DistanceMoments/Stability.lean) | Covariance accuracy below a vanishing tolerance implies eventual correct grouping. |
| `lem:code` | [`coding`](../lean/DistanceMoments/Reports.lean) | The dependent sum of candidate switch spaces supplies a code with a left inverse on the union of display supports. |
| `prop:reports` | [`positive_reports`](../lean/DistanceMoments/Reports.lean) | Interior switches and a positive common background give positive normalized report probabilities. |
| `cor:alias` | [`report_fiber`](../lean/DistanceMoments/Reports.lean) | With exact decoding the coded laws of binary cacti coincide exactly under the graph and transfer correspondence. |
| `thm:risk` | [`brier`](../lean/DistanceMoments/Reports.lean) | The excess population Brier risk is squared Euclidean distance between masses. |
| `thm:sample` | [`sample_bound`](../lean/DistanceMoments/Frequentist.lean) | A rival beats or ties the true score with probability bounded by the centered loss variance divided by sample size and squared risk gap. |
| `thm:bayes` | [`bayes`](../lean/DistanceMoments/Bayes.lean) | The posterior and sampling probabilities normalize. Equal laws preserve prior odds. Different laws give an exponential bound in expectation. |
| `thm:selection` | [`selection`](../lean/DistanceMoments/Selection.lean) | For weighted path tables the empirical comparison targets report probabilities and the Bayesian posterior obeys the affinity bound. Exact codes preserve metric law distinctions. |

## Input conventions

[Defs.lean](../lean/DistanceMoments/Defs.lean) indexes edges separately from vertices and labels. `Cactus.valid` checks simplicity, connectivity, the tip and internal degrees, the enumeration of all simple cycles, their disjointness and size, and the incoming and exterior edges at each hybrid. Finite edges and positive vertex degrees suffice. There is no rootedness axiom. The graph class includes root-suppressed binary level-1 networks with the stated cycle restriction. A transfer can contribute at either endpoint of a bridge. The signed sum at an edge includes both contributions.

`DisplayPaths` is a witness table of simple paths avoiding the deleted edges. `Proof.paths` provides existence and cost independence. The matrix type uses ordered pairs, including the diagonal. A quartet is an embedding of four indices into the labels. The abstract affine arguments apply beyond graph-derived matrices. `Interior` makes every switch weight positive, including when some probabilities are one half. The convention for bit one is the probability attached to the second incoming edge.

## From distances to the graph

[Graph.lean](../lean/DistanceMoments/Graph.lean), [Paths.lean](../lean/DistanceMoments/Paths.lean) and [Cuts.lean](../lean/DistanceMoments/Cuts.lean) work with walks and simple paths in the underlying graph. A cut with a unique possible crossing on a simple path tests path membership by its endpoints. Removing a bridge or a pair of edges on the same cycle gives the required cuts. [Branch.lean](../lean/DistanceMoments/Branch.lean) and [Ports.lean](../lean/DistanceMoments/Ports.lean) give leaf witnesses and prevent another cycle from splitting multiple attachment groups. These facts justify the affine expansion in [Affine.lean](../lean/DistanceMoments/Affine.lean).

[Product.lean](../lean/DistanceMoments/Product.lean) and [Scan.lean](../lean/DistanceMoments/Scan.lean) evaluate expectations by finite sums. The squared quadratic residual and its alternating sum over a pair of bits yield isolation. [Matching.lean](../lean/DistanceMoments/Matching.lean) pairs bits via recovered parameters, preserving weights and matrices under the induced switch equivalence.

The fixed-skeleton argument in [Align.lean](../lean/DistanceMoments/Align.lean) transfers a quartet between two networks. After the incoming edges are aligned, [Transfer.lean](../lean/DistanceMoments/Transfer.lean) cancels the hybrid terms on paths and [RecoverBridges.lean](../lean/DistanceMoments/RecoverBridges.lean) tests the remaining signed bridge costs at arbitrary vertices using tips in separate branches.

[Common.lean](../lean/DistanceMoments/Common.lean) defines `Cactus.Concordant` for different graph and switch types. Its witnesses are bijections on vertices, edges and cycles, together with the transfer function. The proof of `network` reconstructs them directly.

* [Chain.lean](../lean/DistanceMoments/Chain.lean), [LineOrder.lean](../lean/DistanceMoments/LineOrder.lean) and [Betweenness.lean](../lean/DistanceMoments/Betweenness.lean) compare the nested chain cuts. Absolute response differences give twice the chain distance. Consecutive values detect adjacent ports.
* [Rows.lean](../lean/DistanceMoments/Rows.lean) identifies the hybrid from two distinct nonzero entries of its row. Row equality is exactly equality of ports, including a possible zero row. [Wiring.lean](../lean/DistanceMoments/Wiring.lean) transports the rows and port relations between matching switches.
* [Calibration.lean](../lean/DistanceMoments/Calibration.lean) and [Metric.lean](../lean/DistanceMoments/Metric.lean) subtract the contribution of each cycle from the mean, assigning half its circumference to the hybrid bridge. This produces equal positive contracted tree metrics on both sides.
* [Median.lean](../lean/DistanceMoments/Median.lean), [Regions.lean](../lean/DistanceMoments/Regions.lean) and [PortMedian.lean](../lean/DistanceMoments/PortMedian.lean) implement the contracted tree by equivalence on all bridge cuts. The metric on raw vertices is a pseudometric. Zero distance means equality of contracted nodes. Leaf medians cover these nodes.
* [Coordinates.lean](../lean/DistanceMoments/Coordinates.lean) compares the profiles of corresponding medians using the triangle inequality and a branch equality. [Vertices.lean](../lean/DistanceMoments/Vertices.lean) expands each cycle node by its recovered ports. [Neighbors.lean](../lean/DistanceMoments/Neighbors.lean) and [Reindex.lean](../lean/DistanceMoments/Reindex.lean) build the incidence-preserving bijections. [Isometry.lean](../lean/DistanceMoments/Isometry.lean) proves the edgewise length identity. Its transfer at a cycle is the difference in half circumferences.
* The reverse implication in [Topology.lean](../lean/DistanceMoments/Topology.lean) transports each retained path cut under the edge map and sums its costs. It reindexes and optionally complements switches, respecting their product weights.

The published mean-distance results of Xu and Ané provide background. The graph proof has no premise identifying a mixed network representation.

## Statistical scope

[Sensor.lean](../lean/DistanceMoments/Sensor.lean) uses an arbitrary probability space of errors. Conditional on each switch the same error measure is used. [Measurement.lean](../lean/DistanceMoments/Measurement.lean) proves the conditional moment expansions by integration. [Correction.lean](../lean/DistanceMoments/Correction.lean) averages them over switches. The assumptions state integrability and centering explicitly. The normal moment identities used to specialize to Gaussian noise appear in the discussion.

[Decision.lean](../lean/DistanceMoments/Decision.lean) specifies the variance and polynomial determinant test and the grouping test. The filter statements in [Stability.lean](../lean/DistanceMoments/Stability.lean) take errors below tolerance and convergence of the named fields as hypotheses. In the paper the application to empirical moments uses the usual Chebyshev and finite-intersection bounds. The derivation of those inputs from an infinite sampling process, and weak convergence against continuous functions, are statistical interpretations outside these targets.

[Inference.lean](../lean/DistanceMoments/Inference.lean) specifies a separate finite observation experiment. A common full-support mass contaminates the codes. `Proof.selection` uses finite switch tables with candidate-dependent edge and switch types. A table specifies a list of path edges for each label pair. The score and posterior algebra requires no topological identifiability hypothesis. `Proof.report_fiber` applies the graph theorem when the tables are retained paths of binary cacti. Coarse reports can identify candidates that differ in their clean matrix laws.

The algebraic statements in the paper correspond to the Lean declarations above. Choosing a positive representative numerically, operation counts and the [rational implementation](../src/distance_moments.py) belong to the implementation discussion. The [regression checks](../checks/verify.py) compare that implementation to direct enumeration and independent moment calculations.

## Verification

The [audit](../lean/scripts/Audit.lean) imports all library modules and the Solution with proof bodies. It checks transitive axioms of the project declarations and records proof dependencies at the numbered theorem boundary. The only permitted axioms are `Classical.choice`, `Quot.sound` and `propext`. Challenge contains the benchmark placeholders. Solution and the library contain no proof holes. See [verification instructions](../VERIFICATION.md) for the pinned build and independent kernel comparisons.
