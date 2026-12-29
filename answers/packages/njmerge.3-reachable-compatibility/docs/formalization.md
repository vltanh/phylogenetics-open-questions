# Paper-to-Lean correspondence

All public target signatures and the Challenge's definitions are mechanically copied
from the library. The Solution imports the proof library and restates those signatures.
The Challenge is independent and imports Mathlib only.

| Paper result or component | Library source and declarations | Palomar target |
|---|---|---|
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
| Lemma 7, splitting labels | `Main.compatible_preimage` | Same name |
| Lemma 7, disjoint input compatibility | `Main.initial_compatible` | Same name |
| Lemma 7, compatible prefixes | `Main.compatible_prefix` | Same name |
| Lemma 7, first incompatible update | `Main.first_bad_update` | Same name |
| Proposition 9, singleton | `Main.feasible_singleton` | Same name |
| Proposition 9, split recurrence | `Main.feasible_split` | Same name |
| Proposition 9, full profile | `Main.compatible_feasible` | Same name |
| Theorem 11, existence of an admissible pair | `Main.exact_progress` | Same name |
| Theorem 11, reconstruction of the previous profile | `Main.exact_lift` | Same name |
| Theorem 11, redundant row | `Main.collapsed_side` | Same name |
| Theorem 11, conflicting row | `Main.collapsed_conflict` | Same name |
| Lemma 10, private label elimination | `Main.private_reduction` | Same name |

## Representation

The canonical namespace is `ReachableNJ` and the comparison targets use `ReachableNJChallenge`. File names in the table identify source modules. `Tree.WellFormed` enforces disjoint label sets at each split. `Tree.Displays` asks for a descendant cluster containing one side and excluding the other. `Compatible` requires the exact union of the profile labels. `Feasible` uses a supplied nonempty set, permitting unconstrained active labels. Only rows meeting the set in at least three labels must be displayed.

The matrix entries are rational. `strict_metric_realization` includes a separate integer witness for each entry and quantitative upper and lower bounds off the diagonal. `Schedule` records the pair and relabeling bijections. The implementation and paper may order identifications differently within the permitted history. The proof of the first incompatible step uses prefix order.

`Allowed` identifies the second label with the first, keeps the active labels except the second, and tests every mapped row. The executable uses a fresh name. By symmetry of the two sides and the labels within each side, the collapsed row lemmas apply to any orientation. Similarly the private-label lemma places the private label in the first slot.

## Scope

The formal construction covers occurrence maps, actual binary trees, integer-valued forcing matrices, compatible prefixes and the first incompatible update. The formal test gives the split equivalence, private-label removal, collapsed row rules, progress and lifting on quartet profiles. The reduction to typed schedules, complexity arguments, binary input encoding and Python implementation are paper-level steps. The exact quartet rule always makes progress on compatible inputs. It addresses the failure mechanism in NJMerge and gives a test parameterized by the residual taxon set. Worst-case scalability and performance on large empirical data remain unresolved.

The finite proof gives a sufficient two-cherry construction for pairwise compatibility. The converse criterion, the five-leaf classification and the complexity consequences use the paper arguments. The exact progress result applies to an individual step. Induction on label count and expansion of the recorded pairs give the full output tree.

## Verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

The inverse matrices have integer entries and a uniform integral shift makes the inequalities strict. Pendant covariance preserves the forced suffix. For a relabeling, take inverse images of clusters and suppress empty parts. Occurrence projection and terminal lifting yield the rejection criterion. The subtree recurrence excludes sibling witnesses for required triples. Erasing a private leaf and expanding its mate give inverse feasibility implications. Joint membership in every nonsingleton cluster preserves each separation under cherry contraction.

The [graph checks](../checks/verify.py) use edge removal to test displayed quartets. They compare the solver to enumeration, reconstruct the join tree, check exact decisions along forced histories, and exercise chains where private labels eliminate the entire input or leave an incompatible core.
