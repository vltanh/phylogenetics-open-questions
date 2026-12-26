# Paper-to-Lean correspondence

All public target signatures and the Challenge's definitions are mechanically copied
from the library. The Solution imports the proof library and restates those signatures.
The Challenge is independent and imports Mathlib only.

| Paper result or component | Library source and declarations | Palomar target |
|---|---|---|
| Lemma 2, pairwise criterion | `Pairs.pairwise_tree_iff` | Same name |
| Lemma 2, disjoint initial occurrence copies | `Occurrences.disjoint_initial_occurrences` | Same name |
| Lemma 2, explicit step | `Occurrences.label_transition` | Same name |
| Lemma 2, skipped first occurrences | `Occurrences.first_step_unchanged` | Same name |
| Lemma 2, both merged labels are present | `Occurrences.nonfirst_step_labels` | Same name |
| Lemma 2, no input row contains both labels | `Occurrences.no_row_contains_both` | Same name |
| Lemma 2, actual binary tree for every intermediate pair | `Trees.Tree.pairwise_tree`, `Occurrences.current_pair_tree` | `current_pair_tree` |
| Lemma 2, source/terminal compatibility equivalence | `Trees.compatible_lift_iff`, `Occurrences.terminal_compatibility_iff` | `terminal_compatibility_iff` |
| Lemma 3, pendant score invariance | `Matrix.qScore_pendant` | Same name |
| Lemma 3, covariance under reduction | `Matrix.reduce_pendant` | Same name |
| Lemma 4, literal row and Q formulas, strict forcing | `Force.q_expand_pair`, `q_expand_mixed`, `q_expand_rest`, `forces_expand` | `forces_expand` |
| Lemma 4, exact reverse-reduction formula and bounds | `Matrix.reduce_expand`, `bounded_expand` | Used by metric target |
| Proposition 5, arbitrary schedules, integer strict metrics and amplitude/length bounds | `Schedule.schedule_realization`, `realizes_pendant_iff`, `amplitude_bound`, `steps_bound`, `strict_metric_realization` | `strict_metric_realization` |
| Corollary 6, five-label obstruction | `Pairs.obstruction_incompatible` | Same name |
| Lemma 7, splitting labels | `Main.compatible_preimage` | Same name |
| Lemma 7, disjoint input compatibility | `Main.initial_compatible` | Same name |
| Lemma 7, compatible prefixes | `Main.compatible_prefix` | Same name |
| Lemma 7, first incompatible update | `Main.first_bad_update` | Same name |
| Proposition 9, singleton | `Main.feasible_singleton` | Same name |
| Proposition 9, split recurrence | `Main.feasible_split` | Same name |
| Proposition 9, full profile | `Main.compatible_feasible` | Same name |
| Proposition 9, unused labels and empty profiles | `Run.active_compatibility_iff` | Same name |
| Lemma 10, private label elimination | `Main.private_reduction` | Same name |
| Lemma 10, admitting a fixed mate | `Mate.fixed_mate_allowed` | Same name |
| Lemma 10, simultaneous row removal | `Mate.fixed_mate_reduction` | Same name |
| Theorem 11, surviving rows | `Update.allowed_iff_surviving` | Same name |
| Theorem 11, expansion of a given reduced tree | `Cherry.graft_witness` | Same name |
| Theorem 11, cherry characterization | `Cherry.allowed_iff_siblings` | Same name |
| Theorem 11, existence of an admissible pair | `Main.exact_progress` | Same name |
| Theorem 11, reconstruction of the previous profile | `Main.exact_lift` | Same name |
| Theorem 11, redundant row | `Main.collapsed_side` | Same name |
| Theorem 11, conflicting row | `Main.collapsed_conflict` | Same name |
| Theorem 11, maximal histories | `Run.maximal_run_exists` | Same name |
| Theorem 11, completion and reconstruction | `Run.exact_run_iff` | Same name |

## Representation

The canonical namespace is `ReachableNJ` and the comparison targets use `ReachableNJChallenge`. File names in the table identify source modules. `Tree.WellFormed` enforces disjoint label sets at each split. `Tree.Displays` asks for a descendant cluster containing one side and excluding the other. `Compatible` requires the exact union of the profile labels. `Feasible` uses a supplied nonempty set, permitting unconstrained active labels. Only rows meeting the set in at least three labels must be displayed.

The matrix entries are rational. `strict_metric_realization` includes a separate integer witness for each entry and quantitative upper and lower bounds off the diagonal. `Schedule` records the pair and relabeling bijections. The literal occurrence proof uses index order. The certificate groups identifications by original taxon. Within each class the existing representative is joined to its next copy. The proof of the first incompatible step uses prefix order.

`Allowed` identifies the second label with the first, keeps the active labels except the second, and tests every mapped row. The executable uses a fresh name. `Apart` excludes collisions across the split. `surviving` indexes the mapped rows that retain four distinct labels. `allowed_iff_surviving` proves that this pair of checks is exact in every row orientation. `PairedWith` likewise covers both choices of side and order.

`ExactRun` records accepted joins and allows a stop only when every distinct active pair fails the test. Its final label alone need not account for every active label on an infeasible profile. Under feasibility, `exact_run_iff` proves that the history contracts the full active set. The tree produced by `rebuild` from that history has the prescribed leaves and displays every initial row. The proof permits any order of admissible choices, so it applies to any score order and any tie breaking.

## Scope

Lean proves the pairwise criterion, the incompatible five-label example, occurrence maps, strict integer metric forcing for typed schedules and the first incompatible update. The exact quartet rule has a split recurrence, a fixed-mate reduction and an admissibility criterion in terms of cherries. Every maximal legal history on a feasible nonempty active set reaches a single label and reconstructs a displaying tree. The paper assembles the schedule from the occurrence maps and supplies the complexity arguments and the encoding of larger binary trees. The Python implementation and practical performance are outside the formal model.

## Verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

The inverse matrices have integer entries and a uniform integral shift makes the inequalities strict. Pendant covariance preserves the forced suffix. For a relabeling, take inverse images of clusters and suppress empty parts. Occurrence projection and terminal lifting yield the rejection criterion. The subtree recurrence excludes sibling witnesses for required triples. Restricting a witness and grafting a leaf beside its fixed mate give inverse feasibility implications. Joint membership in every nonsingleton cluster preserves each separation under cherry contraction.

The [graph checks](../checks/verify.py) use edge removal to test displayed quartets. They compare each sampled proposal with all displaying trees on the active labels, reconstruct the join tree and check exact decisions along forced histories. The reductions are exercised on private-label chains, on fixed-mate cycles with no private labels and on profiles retaining an incompatible subprofile.
