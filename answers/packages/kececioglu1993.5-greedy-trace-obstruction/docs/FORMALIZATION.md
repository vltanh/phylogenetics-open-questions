# Correspondence between the paper and Lean

The [paper](paper.tex) and [formalization manifest](../lean/palomar/GreedyTrace/formalization.yaml) use the labels below. The [Challenge](../lean/palomar/GreedyTrace/Challenge.lean) imports the definitions. The [Solution](../lean/palomar/GreedyTrace/Solution.lean) applies the indicated theorems. The [target map](../checks/target-map.json) links the exported statements to their proofs.

| Paper result | Proof source | Declarations |
| --- | --- | --- |
| Weights and frontier connectivity (`prop:instance`) | [Main](../lean/GreedyTrace/Main.lean) | `bounded_matching_weights` |
| Weights and frontier connectivity (`prop:instance`) | [Prefix](../lean/GreedyTrace/Prefix.lean) | `interval_balanced` |
| Weights and frontier connectivity (`prop:instance`) | [Witness](../lean/GreedyTrace/Witness.lean) | `frontier_centre` |
| Termination (`prop:termination`) | [Termination](../lean/GreedyTrace/Termination.lean) | `greedy_exists`, `initial_greedy_exists` |
| Cut inequalities (`lem:rectangle`) | [Numeric](../lean/GreedyTrace/Numeric.lean) | `rectangle_cut_bound`, `no_y_cut_bound` |
| A forced prefix (`lem:prefix`) | [Cuts](../lean/GreedyTrace/Cuts.lean) | `unique_minimum`, `minimum_iff_singleton` |
| A forced prefix (`lem:prefix`) | [Prefix](../lean/GreedyTrace/Prefix.lean) | `suffix_minimum` |
| A residual budget (`prop:budget`) | [Base](../lean/GreedyTrace/Base.lean) | `run_le_budget`, `small_tail_bound`, `clique_alignment_lower` |
| A residual budget (`prop:budget`) | [Prefix](../lean/GreedyTrace/Prefix.lean) | `controlled_bound` |
| Arbitrary continuation (`thm:robust`) | [Main](../lean/GreedyTrace/Main.lean) | `quantitative_obstruction`, `ratio_certificate`, `no_constant_factor` |
| The singleton threshold (`lem:threshold`) | [Threshold](../lean/GreedyTrace/Threshold.lean) | `mismatch_bound`, `loss_lower`, `suffix_threshold` |
| The cut at five (`lem:five`) | [Threshold](../lean/GreedyTrace/Threshold.lean) | `five_cost`, `five_minimum` |
| Choosing an end (`prop:ends`) | [Ends](../lean/GreedyTrace/Ends.lean) | `end_threshold`, `end_split`, `last_whole`, `greedy_to_ends` |
| Exact greedy value (`thm:exact`) | [Evaluation](../lean/GreedyTrace/Evaluation.lean) | `split_value`, `endpoints_score`, `exact_greedy` |
| Exact greedy value (`thm:exact`) | [Witness](../lean/GreedyTrace/Witness.lean) | `witness_score` |
| A partition bound (`lem:partition`) | [Partition](../lean/GreedyTrace/Partition.lean) | `partition_bound`, `run_optimum_bound` |
| A closed formula (`lem:closed`) | [ClosedForm](../lean/GreedyTrace/ClosedForm.lean) | `best_suffix` |
| Sharp continuation bound (`thm:tail`) | [Continuation](../lean/GreedyTrace/Continuation.lean) | `exact_continuation` |
| Optimal trace (`thm:opt`) | [Alignments](../lean/GreedyTrace/Alignments.lean) | `alignment_bound`, `alignment_optimum` |
| No constant factor (`cor:gap`) | [Witness](../lean/GreedyTrace/Witness.lean) | `no_endpoint_factor` |

## Definitions and scope

[Defs](../lean/GreedyTrace/Defs.lean) uses a finite set of singleton indices and a pointer into the row $Y$. A `Run` earns the score of its legal columns. A `ControlledRun` minimizes only in untouched suffixes of size at least ten. A `GreedyRun` minimizes at every step. The `Alignment` score sums over unordered pairs and matching edges with equal ranks.

[Variants](../lean/GreedyTrace/Variants.lean) identifies the exposed character by a Boolean, with false for $Y_0$ and true for $Y_1$. The `EndRun` relation permits a fresh choice of end in each column until one $Y$ character is taken. The `LastRun` relation handles its partner and allows arbitrary continuation once the row is exhausted. The winner on this family consumes the remaining characters together.

The `hasCentre` predicate asserts that some exposed singleton meets every other frontier character. In `frontierEdge`, `none` denotes the exposed $Y$ position. The complementary map on cuts is proved in [Ends](../lean/GreedyTrace/Ends.lean). The [witness](../lean/GreedyTrace/Witness.lean) computes the forward alignment score directly from the ranks.

The model defines the family by its clique and matching scores. Lean proves a common neighbor property on the frontiers, the column comparisons, the run bounds and the scores of explicit rank assignments. The paper interprets the published algorithm on a connected frontier, assembles the columns from alternating ends and derives the asymptotic ratio. Literature interpretation and numerical diagnostics are outside Lean.
