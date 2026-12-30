# Correspondence between the paper and Lean

The [paper](paper.tex) and [formalization manifest](../lean/palomar/TraceCut/formalization.yaml) use the labels below. The [Challenge](../lean/palomar/TraceCut/Challenge.lean) imports the definitions. The [Solution](../lean/palomar/TraceCut/Solution.lean) applies the indicated theorems. The [target map](../checks/target-map.json) links the exported statements to their proofs.

| Paper result | Proof source | Declarations |
| --- | --- | --- |
| A pairwise forest (`prop:structure`) | [Windows](../lean/TraceCut/Windows.lean) | `structural_certificate` |
| The weighted optimum (`thm:opt`) | [Optimum](../lean/TraceCut/Optimum.lean) | `score_upper_bound`, `greedy_score`, `left_witness_score`, `right_witness_score`, `optimum_exact` |
| Precedence and cut weights (`lem:cuts`) | [Greedy](../lean/TraceCut/Greedy.lean) | `immediate_component_graph_empty`, `full_order_left_to_anchors`, `full_order_anchors_to_left`, `cut_left`, `cut_right`, `cut_bridge`, `cut_rightBridge`, `minimum_column_unique`, `choose_column_is_minimum` |
| The forward run (`thm:policy`) | [Greedy](../lean/TraceCut/Greedy.lean) | `burn_prefix_all_left`, `anchor_minimum_unique`, `greedy_certificate` |
| The numerical gap (`cor:no-factor`) | [Optimum](../lean/TraceCut/Optimum.lean) | `unit_total`, `unit_optimum`, `unit_greedy_score`, `no_constant_factor` |
| The numerical gap (`cor:no-factor`) | [Greedy](../lean/TraceCut/Greedy.lean) | `unit_goods_small` |
| Reversal (`cor:reverse`) | [Optimum](../lean/TraceCut/Optimum.lean) | `forward_reverse_scores`, `no_constant_factor_bidirectional` |
| Reversal (`cor:reverse`) | [Greedy](../lean/TraceCut/Greedy.lean) | `reversed_weights_small` |
| Adaptive direction (`thm:walk`) | [Windows](../lean/TraceCut/Windows.lean) | `canonical_step`, `canonical_walk`, `walk_separates`, `walk_bound`, `adaptive_anchor_cost`, `adaptive_anchor_gap` |
| Bounded lookahead (`thm:horizon`) | [Lookahead](../lean/TraceCut/Lookahead.lean) | `horizon_candidate`, `horizon_bound`, `horizon_run`, `horizon_cost`, `horizon_gap` |
| Order and reflection (`prop:pair`) | [GridOrder](../lean/TraceCut/GridOrder.lean) | `grid_pairwise`, `grid_reverse` |
| Exact optimum for the short rows (`thm:grid`) | [GridScore](../lean/TraceCut/GridScore.lean) | `grid_pair_bound`, `grid_totals`, `schedule_scores`, `alternative_scores`, `grid_optimal` |
| Forced source components (`lem:source`) | [GridFrontier](../lean/TraceCut/GridFrontier.lean) | `lead_unreachable`, `grid_sources` |
| Best source-restricted score (`thm:source`) | [GridFrontier](../lean/TraceCut/GridFrontier.lean) | `forced_prefix`, `forced_score` |
| Best source-restricted score (`thm:source`) | [GridWitness](../lean/TraceCut/GridWitness.lean) | `grid_attain`, `grid_cost` |
| Arbitrary changes of direction (`thm:flexible`) | [GridFlexible](../lean/TraceCut/GridFlexible.lean) | `guard_barrier`, `adaptive_separation`, `adaptive_cost` |
| Unit weights and fixed size (`cor:gap`) | [GridFlexible](../lean/TraceCut/GridFlexible.lean) | `unity_gap`, `fixed_size_gap` |

## Definitions and scope

[Defs](../lean/TraceCut/Defs.lean) describes each vertex, input edge, rank map and cut of the three-row family. The `Alignment` fields give precisely the strict inequalities along the rows. Equal ranks realize an edge and unused ranks can be deleted. The proof of `optimum_exact` compares all assignments with explicit attaining alignments. The graph used by `ComponentArc` tests both extended components. Its negative immediate test includes the restricted-tail case, while the positive full-order proofs have exposed tails. The column table lists all connected candidates before an indexed edge is lost. The test for the final anchors includes disconnected subsets too.

[GridDefs](../lean/TraceCut/GridDefs.lean) defines `CutWalk` through the least or greatest remaining rank at each reached interval. `HorizonWalk` uses an upper bound on the immediate loss whenever the interval is longer than the planning horizon. The manuscript explains why a plan competitive with consecutive singleton steps satisfies that bound. In the code `B` is the budget $D$.

In the short-row construction, `GridOrdered` imposes strict rank inequalities at each immediate successor. `GridComp`, `GridArc` and `GridReach` give connectivity, component precedence and directed paths. `GridSource` requires every predecessor by a directed path to be reachable in return. The tail flag permits either the exposed component alone or its extension. The schedule in `grid_attain` has one connected source column at each step. A step has either no live boundary edges or a source supercomponent consisting of a single vertex, so a minimum cut can select the column.

`GridFlexible` uses emission times, possibly from different ends. The direction and tail convention are shared by all vertices emitted at a given time. The first-guard argument in `guard_barrier` and the pair exclusion in `adaptive_separation` need only eligibility. `adaptive_cost` attains the bound by a forward schedule.

The three-row model uses explicit frontier components and column tables. The manuscript identifies them with the source construction, assembles the spacer steps and relates the lookahead objective to the budget hypotheses. The short-row model defines the source condition on actual exposed vertices. Mixed extraction times relax the condition that an output must form a legal alignment. The manuscript explains why a scan from either end satisfies this relaxation. Finite tests and literature interpretation are outside Lean.
