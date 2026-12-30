# Correspondence between the paper and Lean

The [manuscript](paper.tex) and [formalization manifest](../lean/palomar/MDCAnomaly/formalization.yaml) use the same labels. Each row maps a numbered argument to its source declarations. The [target map](../checks/target-map.json) connects them to the `MDCAnomalyChallenge` statements in [Challenge](../lean/palomar/MDCAnomaly/Challenge.lean) and [Solution](../lean/palomar/MDCAnomaly/Solution.lean). The declaration audit checks the proofs and their dependencies.

| Paper argument | Source | Declarations |
| --- | --- | --- |
| Compression of ordered histories (`lem:compress`) | [Compress](../lean/MDCAnomaly/Compress.lean) | `project_payoff`, `project_pair`, `project_paths`, `project_branch`, `project_walk` |
| Population clade weights (`prop:weights`) | [Compress](../lean/MDCAnomaly/Compress.lean) | `one_clade` |
| Population clade weights (`prop:weights`) | [Linear](../lean/MDCAnomaly/Linear.lean) | `walk_linear`, `singleton_cost`, `expected_score` |
| Optimizing a subtree (`lem:best`) | [Minimum](../lean/MDCAnomaly/Minimum.lean) | `taxa_nonempty`, `code_taxa`, `cut_iff`, `fork_sizes`, `fork_cut`, `best_lower`, `best_attained` |
| General anomaly and tie tests (`thm:test`) | [Optimal](../lean/MDCAnomaly/Optimal.lean) | `tests_iff`, `anomaly_test`, `anomaly_iff` |
| General anomaly and tie tests (`thm:test`) | [Calibration](../lean/MDCAnomaly/Calibration.lean) | `optimum_at` |
| Polynomial scores (`lem:polynomial`) | [Polynomials](../lean/MDCAnomaly/Polynomials.lean) | `mass_polynomial`, `walk_polynomial`, `expected_polynomial`, `contrast_polynomial` |
| Sign regions (`thm:cells`) | [Cells](../lean/MDCAnomaly/Cells.lean) | `candidate_iff`, `sign_cells` |
| Possible powers (`lem:spectrum`) | [Spectrum](../lean/MDCAnomaly/Spectrum.lean) | `leaf_count`, `variable_branch`, `single_edge`, `score_spectrum` |
| Finite comparison changes (`thm:cuts`) | [Changes](../lean/MDCAnomaly/Changes.lean) | `edge_crossings` |
| Finite comparison changes (`thm:cuts`) | [Cells](../lean/MDCAnomaly/Cells.lean) | `critical_values` |
| Finite comparison changes (`thm:cuts`) | [Axis](../lean/MDCAnomaly/Axis.lean) | `axis_cells` |
| Cherry intervals (`cor:cherry`) | [Changes](../lean/MDCAnomaly/Changes.lean) | `cherry_interpolation`, `cherry_interval` |
| Neighbor and rival contrasts (`prop:gaps`) | [Representatives](../lean/MDCAnomaly/Representatives.lean) | `five_gap_values`, `nni_gaps`, `five_local` |
| Exhaustion of competitors (`lem:screen`) | [Representatives](../lean/MDCAnomaly/Representatives.lean) | `five_alternatives` |
| Full zone for the balanced clade with outgroup (`thm:five`) | [Regions](../lean/MDCAnomaly/Regions.lean) | `five_optimum`, `five_uniqueness`, `five_minimum`, `closest_ordered`, `invisible_region` |
| Stem thresholds and cherry order (`thm:stem`) | [Stem](../lean/MDCAnomaly/Stem.lean) | `stem_thresholds`, `inward_cherries` |
| Exact local obstruction (`prop:witness`) | [Stem](../lean/MDCAnomaly/Stem.lean) | `sharp_slice` |
| Exact local obstruction (`prop:witness`) | [Main](../lean/MDCAnomaly/Main.lean) | `rational_nni_gaps`, `witness_normalized`, `witness_nonnegative`, `reference_cost`, `rival_cost`, `strict_nni_local`, `quantitative_nni_margin`, `minimum_nni_margin_attained`, `nonlocal_improvement`, `five_taxon_trap`, `gamma_positive`, `gamma_below_local_margin` |
| Exact local obstruction (`prop:witness`) | [Calibration](../lean/MDCAnomaly/Calibration.lean) | `witness_scores`, `witness_nni_agreement`, `profile_witness`, `global_witness` |
| Exact local obstruction (`prop:witness`) | [Ideal](../lean/MDCAnomaly/Ideal.lean) | `witness_support` |
| Subtrees and crossing clades (`lem:clades`) | [Clades](../lean/MDCAnomaly/Clades.lean) | `mask_bit`, `fits`, `pieces_full`, `pieces_split`, `pieces_pos`, `pieces_disjoint`, `dc_fork`, `part_taxa`, `part_pieces`, `part_cost` |
| Subtrees and crossing clades (`lem:clades`) | [ChangesClade](../lean/MDCAnomaly/ChangesClade.lean) | `crossing_cost` |
| Cost under substitution (`lem:substitute`) | [Substitution](../lean/MDCAnomaly/Substitution.lean) | `substitution_membership`, `substitution_valid`, `substitution_subset`, `block_occurs`, `substitution_pieces`, `substitution_cost` |
| Cost under substitution (`lem:substitute`) | [BlockMoves](../lean/MDCAnomaly/BlockMoves.lean) | `expanded_taxa` |
| Cost under substitution (`lem:substitute`) | [Ideal](../lean/MDCAnomaly/Ideal.lean) | `ideal_score` |
| Interchanges of the expanded tree (`prop:move`) | [ChangesClade](../lean/MDCAnomaly/ChangesClade.lean) | `rotation_crosses`, `nni_crosses` |
| Interchanges of the expanded tree (`prop:move`) | [Size](../lean/MDCAnomaly/Size.lean) | `nni_leaves` |
| Interchanges of the expanded tree (`prop:move`) | [BlockMoves](../lean/MDCAnomaly/BlockMoves.lean) | `expanded_move` |
| Interchanges of the expanded tree (`prop:move`) | [Ideal](../lean/MDCAnomaly/Ideal.lean) | `ideal_margins` |
| Uniform cost bound (`lem:bound`) | [Size](../lean/MDCAnomaly/Size.lean) | `pieces_bound`, `cost_bound` |
| Uniform cost bound (`lem:bound`) | [Persistence](../lean/MDCAnomaly/Persistence.lean) | `bounded_residual` |
| Perturbation budget (`lem:mixture`) | [Main](../lean/MDCAnomaly/Main.lean) | `mixture_margin`, `padding_error_identity`, `padding_error_budget` |
| Perturbation budget (`lem:mixture`) | [Persistence](../lean/MDCAnomaly/Persistence.lean) | `survival_budget` |
| Local obstructions at all larger sizes (`thm:persistence`) | [Size](../lean/MDCAnomaly/Size.lean) | `comb_block` |
| Local obstructions at all larger sizes (`thm:persistence`) | [Persistence](../lean/MDCAnomaly/Persistence.lean) | `block_persistence`, `every_size` |

## Interpretation

[Defs](../lean/MDCAnomaly/Defs.lean) uses natural numbers as leaf names and bit `2 ^ i` for taxon `i`. Valid trees have disjoint child taxa at every fork. `sameTopology` allows recursive exchanges of children. For the illustrated shape the integers 1, 2, 3, 4, 0 correspond to a, b, c, d, e. The proper internal masks are 6, 24 and 30. The full mask is 31.

The population formula `mass` is the weight of a prescribed merger sequence. In `walk` the parameter function is evaluated at internal masks, with survival zero assigned to the root for the biological interpretation. `expected` sums the extra-lineage costs over complete histories. The algebraic results allow arbitrary real parameters. The compressed form `flow` gives `cladeWeight` and the identity `expected_score`. The rational list `witnessDistribution` records complete trees at the illustrated point. Its exact costs and positivity checks use rational arithmetic. Theorems `witness_scores` and `witness_nni_agreement` equate the absolute costs and the entire sequence of NNI gaps from the rational lists with the real model.

## Classification

The depth argument of `best` bounds the recursion. A depth at least the size of the taxon set suffices. The Boolean in `tests`, `survives` and `optimal` selects ordinary optimality when false and unique optimality when true. Failure of the ordinary test is a strict anomaly. Success only for the ordinary test is an optimal tie. The finite set `pool` can contain both orientations of a split. Child order leaves the cost unchanged. The calculator fixes the least label in one child when counting topologies.

The inductive predicate `polynomialMap` specifies construction from rational constants and coordinate variables by addition and multiplication. The finite family and signs in `sign_cells` yield the semialgebraic partition. No assumption about connectedness of the sign sets is needed. The edge predicate `varying` selects one survival and holds the others fixed. The proof counts roots of nonzero contrast polynomials and treats an identically vanishing comparison separately.

[FiveWeights](../lean/MDCAnomaly/FiveWeights.lean) calculates the clade polynomials. The paper's H, J and P correspond to `withinCore`, `adjacent` and `remote`. [Representatives](../lean/MDCAnomaly/Representatives.lean) verifies closure under joining disjoint subtrees and lower bounds by polynomial identities. [Regions](../lean/MDCAnomaly/Regions.lean) identifies the minimum, the equality cases and the precise obstruction to a local test.

[Stem](../lean/MDCAnomaly/Stem.lean) proves strict decrease of the comparison polynomials in the stem survival and the exact ordering of the optimality thresholds. It shows that moving the cherry survivals inward from an optimal point gives unique recovery and that the illustrated slice changes global status at the stated rational boundary.

## Block construction

[Persistence](../lean/MDCAnomaly/Persistence.lean) handles any valid replacement block disjoint from the core, with `k + 1` leaves and `k > 0`. The failure law can be any function satisfying `boundedLaw`. The theorem `bounded_residual` supplies this hypothesis for finite distributions. `every_size` exhibits a comb and gives quantitative gaps for the full range of sizes in the theorem.

The [paper](paper.pdf) derives the holding-time weights from the continuous-time coalescent, identifies the conditional mixture after substitution, and discusses the operation cost of state aggregation. The Lean proofs start at the finite transition formula and the finite mixture. See the [source notes](REPORT.md) and [arithmetic checks](../checks/VERIFICATION.md).
