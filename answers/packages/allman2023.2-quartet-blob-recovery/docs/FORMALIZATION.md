# Proof map

The [manuscript](paper.pdf) defines an interval grammar for polygon triangulations. The Lean input is this grammar. The [project](../lean/README.md) uses namespace `QuartetBlob` for definitions, `QuartetBlobProof` for mathematical proofs, and `QuartetBlobDraft` for the separate [Challenge](../lean/palomar/QuartetBlob/Challenge.lean) and [Solution](../lean/palomar/QuartetBlob/Solution.lean) interfaces. [Formalization metadata](../lean/palomar/QuartetBlob/formalization.yaml) gives the statement-level correspondence.

## Mathematical boundary

* Section 2 of the manuscript proves the equivalence between binary outer-labeled planar galled bloblets and legal triangulations, by opening hybrid leaves and identifying consecutive copies in the dual. The semidirected graph embedding, rooted partner and least stable ancestor arguments are in the paper.
* Lean constructs the expanded dual as an undirected graph. A label is assigned to one leaf of that graph for each switching. Display means existence of an edge cut separating the chosen pairs. The formal results derive these cuts from reachability in the graph with the relevant edge removed.
* Theorem 5 gives a predicate characterizing the true cycle of adjacencies on named taxa. Theorem 8 quantifies over a chosen bijection between circular positions and labels. It proves existence equivalence, realization and minimality for that bijection. Traversing the cycle and showing that all its rotations and reversals admit the same graph realizations are paper arguments.
* The interval chart in Lean is a finite mathematical recurrence with noncomputable choice of tied entries. The proof verifies the compressed state bound and score recurrence. The implementation through interval arrays, back pointers, prefix sums and the operation counts are covered by the paper and executable tests.
* The low-level anchor existence and geometric classification of a chorded cycle are in Section 5. The formal statements concern the circular comparison, switching intervals, overlap and support equality.
* The fan theorem proves equality of the projected split sets for each switch. Equality of full unrooted tree topologies, nonisomorphism of networks with different hybrid sets and the resulting probability interpretation are deductions in the paper.
* The statistical statements use finite weighted samples to classify population entries above minimum. The gene-tree interpretation uses the cited population theorem. For displayed trees the formal proof controls coverage of split sets and the success probability of a randomized estimator, even with fixed hybrid positions. In the upper bound, observed split sets have a guaranteed inclusion probability for each supported key. In the lower bound, a private key records a hidden bit at a high projection, and every key has a sufficient switch event. Interpreting these cases under the fair central choice and independent local choices, inverting the inequalities for sample size, and the empirical experiment are outside Lean.

## Definitions

[Model](../lean/QuartetBlob/Model.lean) uses ordered pairs representing unordered keys. A nontrivial key is strictly increasing and its gap difference is strictly between one and $n-1$. [PolygonDefs](../lean/QuartetBlob/PolygonDefs.lean) defines the grammar, copy selection, projection and adjacency predicates. The formal oracle may assign arbitrary values on repeated labels. `Layout`, `TreeLayout` and `ValidRows` compare it only on distinct four-tuples.

[DualDefs](../lean/QuartetBlob/DualDefs.lean) defines graph vertices, parent edges, chosen leaves and reachability after deletion. [ChartDefs](../lean/QuartetBlob/ChartDefs.lean) defines feasible regions, the boundary mask, preference order, chart and recovery. [SampleDefs](../lean/QuartetBlob/SampleDefs.lean) specifies contrast errors, probabilities and deterministic estimators. [ExperimentDefs](../lean/QuartetBlob/ExperimentDefs.lean) specifies local switches, private keys and independent revelation histories.

## Proofs

| Paper | Main proof files under [QuartetBlob](../lean/QuartetBlob) | Scope |
| --- | --- | --- |
| Lemma 1 | Laminar, Dual, Structure, Arity, Binary | Connected symmetric simple graph with every edge a bridge. Degrees are one or three. Selected vertices are distinct leaves. Reachability cuts agree with the interval test. |
| Lemma 2 | Length, Lift, Copy | Cost equals $n+h-1$. On distinct labels, fixed-switch cuts agree with projected support. Existential switching agrees with taking the union of keys. |
| Lemma 3 | Circle | Boundary witness, recovery and injectivity on circular supports. Recovery uses the distinct-label form in the recognition proof. |
| Lemma 4 | Tally, Avoid, Neighbors | Every switching resolves an ordered quartet. Another switching avoids any specified key, giving robustness. |
| Theorem 5 | Cyclic, Pivot, Neighbors, Label, Encoding | Extreme witnesses for opposite pairs, adjacency criterion, transport to arbitrary labels and the graph-cut observation. |
| Lemma 6 | Window, Masks, Overlap, Compression | Projected gaps shared with the exterior are visible at endpoints. Exact score, mask and at most sixteen retained states per cell. |
| Lemma 7 | Chart | With recursion depth at least interval length, retained entries dominate every feasible region at equal mask. |
| Theorem 8 | Recovery, Label, Encoding | Exact recognition at a fixed indexing, verification of recovered order and minimum hybrid count within that indexing. |
| Lemma 9 | Circle | Crossing test for two taxa on one open arc. |
| Lemma 10 | Theta | Union over cut choices, intersections of stars, cardinality test for equality. |
| Theorem 11 | Fan, Ambiguity | Construction for every allowed hybrid subset with switchwise equality of radial split supports. |
| Lemma 12 | Variance | Deterministic count classification under the margin and contrast bounds. |
| Theorem 13 | Variance, Confidence | Cell variance under pairwise moment conditions and the weighted finite-sample risk bound. |
| Proposition 14 | Scarcity | Bernoulli product normalization and a rare-event lower bound for estimation from the ordered sample of full tree split sets. |
| Lemma 15 | CoverRate | `linear_keys` bounds the size of the union of all switched nontrivial splits by $4(n+h-3)$. |
| Theorem 16 | CoverRate | `support_upper` controls the probability of missing a supported split under independent sampling from one finite law. |
| Lemma 17 | Strips, PanelKeys, Flips | `flip_family` constructs legal polygons with identical hybrid positions, private readouts, equal observations on hidden coordinates and sufficient events for every key. |
| Lemma 18 | Genie | `revelation_bound` bounds success in the experiment that exposes the bits with a high projection at some locus. |
| Theorem 19 | WorstCase | `sample_lower` combines revelation with the polygons. A randomized rule assigns nonnegative probabilities with sum at most one to candidate supports. The success bound applies with arbitrary independent auxiliary randomness in the switch records. |

The [paper dependency table](paper_routes.tsv) records direct cross-statement references. The [audit](../lean/scripts/Audit.lean) collects proof dependencies through intermediate declarations. Matching the routes checks the dependency structure. The modeling boundary above describes which mathematical assertions those declarations express.
