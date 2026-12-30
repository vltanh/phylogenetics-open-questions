# Proof map

The [paper](paper.pdf) uses an explicit finite reduction to separate the Markov chain estimates from the geometry of network proposals. In the [library](../lean/FixedTierMixing) the proofs have namespace `FixedTierMixing.Proof`. The [Challenge](../lean/palomar/FixedTierMixing/Challenge.lean) and [Solution](../lean/palomar/FixedTierMixing/Solution.lean) expose the same target names in `FixedTierMixing`.

## Main statement

[Rotation](../lean/FixedTierMixing/Rotation.lean) proves `rotation_bound` with the constant `rotationFactor` in [RotationDefs](../lean/FixedTierMixing/RotationDefs.lean). It gives the cubic inverse-gap bound and both variation times of the paper. [Network](../lean/FixedTierMixing/Network.lean) proves `network_bound` with the radius-one constant `networkFactor` in [NetworkDefs](../lean/FixedTierMixing/NetworkDefs.lean). Here `n` is at least two and `r` is nonnegative. The comparison uses unhalved ordered energy, so the bound on inverse Poincaré gap is twice the comparison constant. The time statement quantifies over positive error, integer times satisfying the real threshold and every initial state.

The geometry enters through the following hypotheses.

* [Samples](../lean/FixedTierMixing/ActionDefs.lean) gives the elementary menu, probabilities, holding and reversibility of support. `proposal` sums every elementary weight in the destination fiber. `neighbors` takes the image and removes the source. The support of the comparison therefore has no loops.
* [ChargedPaths](../lean/FixedTierMixing/RotationDefs.lean) specifies which states a coordinate edit can depart from and bounds the total number of word-coordinate pairs charging a state. The paper identifies a rotation by the minimum leaf below a marked split and the first ancestor with a smaller descendant. The inverse deciphering rule on the actual tree is a manuscript argument. Lean derives the load bound from a decoder with the recovery property.
* [Display3](../lean/FixedTierMixing/LayerDefs.lean) requires bounded fibers on the product words and walks of length at most three for single-coordinate edits. In the application the coordinates are tree growth choices and, when used, disjoint pendant blocks. Singleton coordinates fill out the index range.
* [Staging](../lean/FixedTierMixing/SlotDefs.lean) uses a sequence of sets. In a deterministic step the predecessor sets have a cardinality cap. A pendant step supplies a block, excluded labels, placements, output witnesses and possible predecessors. The proof derives the ratio of incoming to outgoing incidences from their sizes. Sets can overlap and the hypotheses only require moves from the difference.

The manuscript verifies these hypotheses for the proposed chains on leaf-labelled isomorphism classes. Lean checks the local geometry and the consequences of the hypotheses. The full construction of the topology quotient, the identification of the occurrence counts with automorphism ratios, the assignment of marked histories to the sets, the global ladder schedule and the multigraph route schedule are outside the Lean statements. The finite checks exercise those constructions on explicit inputs. In particular, `short_staging` takes the short routes as input. Both network estimates use staging and their respective display conditions.

## Probability and comparison

| Paper label | Lean declarations and argument |
| --- | --- |
| `lem:proposal` | [Sampler](../lean/FixedTierMixing/Sampler.lean) proves `proposal_law` by summing over choices and taking a reverse witness in the destination menu. |
| `lem:mh` | [Metropolis](../lean/FixedTierMixing/Metropolis.lean) proves `metropolis_law` and `flow_floor`. The diagonal absorbs rejected mass. |
| `lem:decay`, `thm:decay` | [Moments](../lean/FixedTierMixing/Moments.lean), [Decay](../lean/FixedTierMixing/Decay.lean) and [Mixing](../lean/FixedTierMixing/Mixing.lean) give `reversible_decay`, `tv_decay` and `tv_mixing`. Off-diagonal Cauchy–Schwarz controls negative eigenvalue effects without a laziness assumption. |
| `lem:warm`, `thm:warm` | [Warm](../lean/FixedTierMixing/Warm.lean) proves `density_burn` by bounding squared density variance by the counting-measure second moment and solving a reciprocal decay inequality. [WarmMixing](../lean/FixedTierMixing/WarmMixing.lean) gives `warm_mixing` from the subsequent geometric contraction. |
| `lem:baseline` | [Estimates](../lean/FixedTierMixing/Estimates.lean) proves `metropolis_weight_symmetric`, `degree_ball_bound`, `path_energy` and `root_transport_congestion`. |
| `lem:path` | [Walk](../lean/FixedTierMixing/Walk.lean) erases loops and reverses paths. [Path](../lean/FixedTierMixing/Path.lean) proves `localized_path` by induction with disjoint departure charges. |
| `lem:product` | [Exchange](../lean/FixedTierMixing/Exchange.lean) and [Tensor](../lean/FixedTierMixing/Tensor.lean) prove `product_variance` by exchanging a coordinate of ordered word pairs. |
| `lem:charges`, `lem:sparse` | [Charges](../lean/FixedTierMixing/Charges.lean) and [ChargedDisplay](../lean/FixedTierMixing/ChargedDisplay.lean) prove `coordinate_variance` and `charged_display` by telescoping the coordinate increments and counting charged states. |
| `lem:decode`, `thm:rotation` | [Marked](../lean/FixedTierMixing/Marked.lean) proves `marked_paths` by a finite image bound. [Rotation](../lean/FixedTierMixing/Rotation.lean) derives `rotation_bound` for any admissible load using a counting-measure estimate and both forms of density decay. |
| `lem:portal`, `lem:display` | [Portal](../lean/FixedTierMixing/Portal.lean) and [Display](../lean/FixedTierMixing/Display.lean) prove `embedded_variance` and `display_variance`. Radius-one balls at the two endpoints cover every departure of a walk of length at most three. |
| `thm:product` | [Product](../lean/FixedTierMixing/Product.lean) gives `product_comparison` and `product_mixing` for an injective display with short routes. |
| `lem:layers` | [Incidence](../lean/FixedTierMixing/Incidence.lean) sums charges in reverse incidence order. [LayerCost](../lean/FixedTierMixing/LayerCost.lean) proves `layers_cost` for nonnested sets. |
| `thm:layer` | [Display](../lean/FixedTierMixing/Display.lean) proves `layer_comparison`. [LayerMixing](../lean/FixedTierMixing/LayerMixing.lean) specializes it to `layer_mixing` for Metropolis proposals. |
| `lem:pendant`, `lem:staging`, `lem:small` | [SlotBounds](../lean/FixedTierMixing/SlotBounds.lean), [Placing](../lean/FixedTierMixing/Placing.lean) and [Small](../lean/FixedTierMixing/Small.lean) prove `pendant_cover`, `staged_layers` and `short_staging`, including the floor in the block size and the small-tier estimate. |
| `thm:sampler`, `thm:network` | [Sampler](../lean/FixedTierMixing/Sampler.lean) proves `sampler_mixing` for a weighted menu and stage data. [Network](../lean/FixedTierMixing/Network.lean) gives the stated network parameters in `network_bound`. |
| `lem:simulation` | [Simulation](../lean/FixedTierMixing/Simulation.lean) proves `simulate_comparison` under a path budget for each positive reference transition. The pure head and tail budgets used in the application are published inputs. |
| `thm:ratio` | [Ratio](../lean/FixedTierMixing/Ratio.lean) proves `ratio_obstruction`. An incoming column of total mass at most one and a missing incoming transition supply the high-mass states. |
| `thm:slow` | [Lower](../lean/FixedTierMixing/Lower.lean) gives `mh_bottleneck` by the chance of staying at the initial state. [Peaks](../lean/FixedTierMixing/Peaks.lean) constructs the normalized law in `two_peaks`. |

## Tree and marker geometry

[GrowthDefs](../lean/FixedTierMixing/GrowthDefs.lean) represents an arc list by a multiset of ordered pairs of natural numbers. The head and tail multisets prescribe indegrees and outdegrees. The stem tip is zero, leaf numbers are positive odd integers, and the split introduced with a leaf has the preceding even number. A tree in [CodeDefs](../lean/FixedTierMixing/CodeDefs.lean) has a prescribed vertex roster. A label-preserving isomorphism permutes the split numbers and fixes the stem tip and leaves. Numberings can be chosen freely on internal vertices. The tree proofs construct the needed permutations.

| Paper label | Lean declarations and argument |
| --- | --- |
| `lem:growth` | [Tube](../lean/FixedTierMixing/Tube.lean) propagates the common path through later insertions. [Rooted](../lean/FixedTierMixing/Rooted.lean) checks reachability after rotating the split. [Regraft](../lean/FixedTierMixing/Regraft.lean) constructs `coordinate_path` for any realization of valid rooted tail edits. |
| `lem:word` | [Encoding](../lean/FixedTierMixing/Encoding.lean) proves `encoded_tree` and `code_path`. [Recover](../lean/FixedTierMixing/Recover.lean) cancels the final growth. [Bijection](../lean/FixedTierMixing/Bijection.lean) proves `code_unique` and `tree_embedding`. [Renaming](../lean/FixedTierMixing/Renaming.lean), [Leaf](../lean/FixedTierMixing/Leaf.lean), [Shrink](../lean/FixedTierMixing/Shrink.lean) and [Surject](../lean/FixedTierMixing/Surject.lean) give the existence and uniqueness theorem `tree_codes`. |
| `lem:hazards` | [DeadBranch](../lean/FixedTierMixing/DeadBranch.lean) proves `hazard_bound` by uniqueness of assigned terminal markers. [Height](../lean/FixedTierMixing/Height.lean) produces a terminal leaf below every arc, and [Safe](../lean/FixedTierMixing/Safe.lean) derives `marker_hazards` for a rooted marked tree. |
| `lem:protected`, `lem:blocked` | [Protected](../lean/FixedTierMixing/Protected.lean) proves `preserve_fork` by mapping paths past the suppressed slot. [Branches](../lean/FixedTierMixing/Branches.lean) proves `marker_cherry`, excluding a split with two marker children below a protected parent. |
| `lem:edits` | [EditDefs](../lean/FixedTierMixing/EditDefs.lean) represents simplicity and acyclicity by absence of duplicate arcs and a bounded strict topological ranking. [Arcs](../lean/FixedTierMixing/Arcs.lean) and [Pendant](../lean/FixedTierMixing/Pendant.lean) prove `pendant_head` and `pendant_tail`, with explicit endpoint, residual incidence and free-shortcut tests. Each conclusion includes equal degree lists, a simple ranked output and an inverse edit. |

## Reference comparison and induced chains

| Paper label | Lean declarations and argument |
| --- | --- |
| `lem:comparison` | [Congestion](../lean/FixedTierMixing/Congestion.lean) gives `routed_card`. [Comparison](../lean/FixedTierMixing/Comparison.lean) proves `route_comparison`, and [Estimates](../lean/FixedTierMixing/Estimates.lean) gives `master_variance_comparison` for normalized scalar inputs. |
| `lem:tree`, `thm:mixing`, `thm:source` | [Lift](../lean/FixedTierMixing/Lift.lean) proves `tree_comparison` by splitting rows and bounding shape overlap. [Comparison](../lean/FixedTierMixing/Comparison.lean) and [Transfer](../lean/FixedTierMixing/Transfer.lean) give `master_comparison` and `mh_mixing` under a reference comparison. The specific Aldous relaxation estimate enters only the alternative calculation in the paper. |
| `lem:hitting` | [Green](../lean/FixedTierMixing/Green.lean) supplies the energy identity and a truncation principle. [Dirichlet](../lean/FixedTierMixing/Dirichlet.lean) proves `hitting_exists` by finite-dimensional invertibility, and [Harmonic](../lean/FixedTierMixing/Harmonic.lean) proves `hitting_rows`. |
| `thm:trace` | [Trace](../lean/FixedTierMixing/Trace.lean) proves `induced_comparison` for the first-step kernel defined by harmonic equations, including energy preservation for restricted masses. [Estimates](../lean/FixedTierMixing/Estimates.lean) gives `trace_gap_comparison` and `simple_tier_density` under the stated numerical inputs. The injection of trees into simple networks is described in the manuscript. |
| `lem:cost` | [Blocks](../lean/FixedTierMixing/Blocks.lean) and [Return](../lean/FixedTierMixing/Return.lean) prove `expected_return`. The return time is the supremum of the finite-horizon first-step expectations. The probabilistic interpretation by monotone convergence is in the manuscript. |

## Verification

The [paper routes](paper_routes.tsv) record the numbered proof dependencies. The [audit](../lean/scripts/Audit.lean) imports the library and the Solution with proof bodies. It calls `collectAxioms` for all project declarations, including private and auxiliary constants, permits only `propext`, `Classical.choice` and `Quot.sound`, and writes the Lean dependency table in `lean/.lake/route_deps.tsv`. The Challenge contains statement placeholders by design and is excluded from this audit.

The [synchronizer](../checks/sync_palomar.py) checks the signatures, definition imports, Solution applications and target lists. The [Comparator replay](../checks/comparator.py) exports the two modules from a local build and invokes Comparator, NanoDa and verified Con-Ron. It requires the corresponding binaries and LeanExport under the pinned toolchain. See the [run commands](../README.md) and the [source audit](../SOURCE_AUDIT.md).
