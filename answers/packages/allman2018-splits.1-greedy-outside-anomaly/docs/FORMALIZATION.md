# Correspondence between the paper and Lean

The [manuscript](paper.tex) and [formalization manifest](../lean/palomar/GreedyAnomaly/formalization.yaml) use the same labels. Each row maps a numbered argument to its source declarations. The [target map](../checks/target-map.json) connects them to the `GreedyAnomalyChallenge` statements in [Challenge](../lean/palomar/GreedyAnomaly/Challenge.lean) and [Solution](../lean/palomar/GreedyAnomaly/Solution.lean). The declaration audit checks the proofs and their dependencies.

| Paper argument | Source | Declarations |
| --- | --- | --- |
| Shared feature codes (`lem:codes`) | [Main](../lean/GreedyAnomaly/Main.lean) | `universe_counts`, `different_compatible_output` |
| Shared feature codes (`lem:codes`) | [Rooted](../lean/GreedyAnomaly/Rooted.lean) | `universe_exact`, `rooted_compatibility` |
| Strict separation (`thm:counterexamples`) | [Rooted](../lean/GreedyAnomaly/Rooted.lean) | `rooted_probability_law`, `rooted_exact`, `rooted_margins` |
| Strict separation (`thm:counterexamples`) | [Main](../lean/GreedyAnomaly/Main.lean) | `msc_probability_law`, `exact_comparison_data`, `six_taxon_counterexample` |
| Strict separation (`thm:counterexamples`) | [Bounds](../lean/GreedyAnomaly/Bounds.lean) | `unrooted_margins` |
| Coordinate stability (`thm:stability`) | [Main](../lean/GreedyAnomaly/Main.lean) | `margin_survives`, `robust_mode`, `robust_split_order` |
| Coordinate stability (`thm:stability`) | [Priorities](../lean/GreedyAnomaly/Priorities.lean) | `coordinate_stability` |
| Coordinate stability (`thm:stability`) | [Bounds](../lean/GreedyAnomaly/Bounds.lean) | `both_witnesses` |
| A sharp transfer (`lem:tv`) | [Transfer](../lean/GreedyAnomaly/Transfer.lean) | `total_variation_tie` |
| Contamination (`thm:contamination`) | [Main](../lean/GreedyAnomaly/Main.lean) | `contamination_bound` |
| Contamination (`thm:contamination`) | [Priorities](../lean/GreedyAnomaly/Priorities.lean) | `mixture_stability`, `contamination_stability`, `point_contamination_tie` |
| Feature correspondence (`lem:graft`) | [Graft](../lean/GreedyAnomaly/Graft.lean) | `graft_hierarchy`, `outside_fibers`, `graft_feature`, `graft_injective`, `graft_size` |
| Failure budget (`lem:budget`) | [Transfer](../lean/GreedyAnomaly/Transfer.lean) | `weighted_budget` |
| Failure budget (`lem:budget`) | [Expansion](../lean/GreedyAnomaly/Expansion.lean) | `event_bounds` |
| Expanded laws (`thm:expansion`) | [Expansion](../lean/GreedyAnomaly/Expansion.lean) | `expanded_law` |

## Interpretation

[Defs](../lean/GreedyAnomaly/Defs.lean) records a lineage as a subset mask and a gene tree as the compatible set of its nontrivial features. Codes use powers of two at the feature masks. For rooted observations the full clade 31 is ignored. For unrooted observations each split is oriented away from f. This gives the same list of compatible triples in both applications.

`rootedStates` and `completedStates` enumerate pair choices in finite ancestral populations and finish above the root. Each ordered sequence has the exponential pure-death weight in the manuscript. `rootedRows` and `computedRows` sum the weights by topology. The kernel checks the table in [Rooted](../lean/GreedyAnomaly/Rooted.lean) by direct reduction. For the six-taxon histories [Packed](../lean/GreedyAnomaly/Packed.lean) checks each block against the recursion, proves that concatenation recovers the complete list, and sums the filtered weights to recover [Table](../lean/GreedyAnomaly/Table.lean). Thus `computed_rows` supplies the table used for the comparisons in [Main](../lean/GreedyAnomaly/Main.lean).

`Margins` includes the closest rival equality, weak bounds with the exact modal gap, and the endpoint bounds used to compare extra events. `Priorities` expresses the strict comparisons on topology and feature events, including all forced and absent ones. The base case has no forced features. For `total_variation_tie`, the finite carrier consists of the topology codes and the point masses sum to one. Its event bounds and the matching singleton give equality for total variation distance. `point_contamination_tie` uses the mass at the greedy topology.

[GraftModel](../lean/GreedyAnomaly/GraftModel.lean) expresses the expansion in terms of sets of taxa. The surjection collapses each added group. A forced feature lies in a fiber, and every old feature meets multiple fibers after lifting. `expanded_law` takes a finite experiment with a success indicator, an event statistic in [0,1] and its joint mass on success. Its input is provided by the multispecies coalescent construction in the [manuscript](paper.tex) and [grafting notes](../EXTENSIONS.md). The finite experiment can record the success indicator and the expanded topology.

[Source interpretation](REPORT.md) and [exact checks](../checks/VERIFICATION.md) detail the biological and computational assumptions.
