import ReachableNJ.Schedule
import ReachableNJ.Occurrences

/-!
The finite reduction is exposed as independently checkable components:
`disjoint_initial_occurrences`, `label_transition`, `first_step_unchanged`,
`nonfirst_step_labels`, `no_row_contains_both`, `current_pair_tree`,
`terminal_compatibility_iff`, and `strict_metric_realization`.

Generic Quartet Compatibility NP-completeness, the elementary characterization
of compatibility of two quartets, and standard bit-complexity bookkeeping are
cited background in the paper. No complexity-class hypothesis is introduced as
a Lean axiom, and no kernel-verification claim is made for this uncompiled draft.
-/
