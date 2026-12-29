# Statement and proof scope

The [theorem map](docs/theorem-map.tsv) associates every numbered result in [the paper](docs/paper.pdf) with its Lean proofs and exported targets. The [target table](checks/target-map.json) specifies the binders for generating each export. The [dependency check](checks/check_routes.py) compares the numbered references used in proofs with the declaration dependencies in Lean.

## Graph rules

[Defs](lean/QuartetOracle/Defs.lean) represents a pairing by walks in complementary color classes. On an undirected graph this is the source's disjoint-path criterion by erasing loops from walks. The [walk](lean/QuartetOracle/Reach.lean), [bridge](lean/QuartetOracle/Bridge.lean) and [suppression](lean/QuartetOracle/Suppression.lean) results apply directly to adjacency relations. The [trace and subset theorems](lean/QuartetOracle/Main.lean) justify finite reductions. Their size parameters use the degree and rank identities specified in the paper.

[SeamDefs](lean/QuartetOracle/SeamDefs.lean), [Shortcuts](lean/QuartetOracle/Shortcuts.lean) and [Crossings](lean/QuartetOracle/Crossings.lean) give the vacant-side rule up to cut size three, the two-edge rules with marks and the product for literal graph joins. [Prefix](lean/QuartetOracle/Prefix.lean) proves the count and cancellation formulas. [Circle](lean/QuartetOracle/Circle.lean) and [Theta](lean/QuartetOracle/Theta.lean) use explicit adjacency on a cyclic interval of natural numbers and on the marked triple bond.

## Marked cubic graphs

[CubicDefs](lean/QuartetOracle/CubicDefs.lean) specifies a finite simple cubic graph with the first neighbor in each edge direction. A marker identifies its edge and must be visible from at least one endpoint. This covers every arrangement needed by the oracle, which puts at most two marks on an edge. The [cut identities](lean/QuartetOracle/Cuts.lean) use the actual edge boundary. [Saturation](lean/QuartetOracle/Saturation.lean) proves the sharp equivalence between guarded cuts and small terminal-free neighborhoods.

[ProjectionDefs](lean/QuartetOracle/ProjectionDefs.lean) specifies the host of a junction, which atoms occur on each marked path, and what remains on taking one side of a cut. [Projection](lean/QuartetOracle/Projection.lean) uses these data to prove that an inclusion-minimal projection protects both shores of each nontrivial three-edge cut. [Obstructions](lean/QuartetOracle/Obstructions.lean) gives the cut criterion and the maximal simple extension of a failed request. All terminal-free sets of boundary at most three in such an extension have size at most one when the subdivision is thin.

[Lookup](lean/QuartetOracle/Lookup.lean) proves the deepest-top lookup under the rooted interval conditions, the distance and copy counts, and the conversion of per-vertex and per-set budgets to the enumeration bound. [Probes](lean/QuartetOracle/Probes.lean) models deterministic adaptive reads and proves a lower bound for disjoint input changes.

## Paper arguments and executable checks

The construction of the bridge tree, cactus, torsos and projected graphs from adjacency lists is a graph argument. The proof identifies the incidence and projection conditions used in Lean. The two paths theorem supplies the web structure of maximal failures. The disk drawing, gluing of plane embeddings, Jordan separation and Whitney uniqueness give the facial test. The RAM proof uses cited cut algorithms, planar embedding, lowest common ancestors and level ancestors. The diamond-chain inputs realize the disjoint changes of the probe theorem.

These graph constructions, external results, topological arguments and implementation costs are outside the Lean statements. The implementation uses independent Python data structures. Its [tests](checks/verify.py) include path enumeration, adjacency perturbations, small-set boundary checks, planar and nonplanar sums, and direct evaluation of turn products.
