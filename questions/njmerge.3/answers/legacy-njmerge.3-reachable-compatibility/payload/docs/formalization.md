# Paper-to-Lean correspondence

This is a complete proof **draft**, reviewed at source level and not compiled.
All public target signatures and the Challenge's definitions are mechanically copied
from the library. The Solution imports the proof library and restates those signatures.
The Challenge is independent and imports Mathlib only.

| Paper result or component | Library source and declarations | Palomar target |
| --- | --- | --- |
| Lemma 2: disjoint initial occurrence copies | `Occurrences.disjoint_initial_occurrences` | Same name |
| Lemma 2: explicit step | `Occurrences.label_transition` | Same name |
| Lemma 2: skipped first occurrences | `Occurrences.first_step_unchanged` | Same name |
| Lemma 2: both merged labels are present | `Occurrences.nonfirst_step_labels` | Same name |
| Lemma 2: no input row contains both labels | `Occurrences.no_row_contains_both` | Same name |
| Lemma 2: actual binary tree for every intermediate pair | `Trees.Tree.pairwise_tree`, `Occurrences.current_pair_tree` | `current_pair_tree` |
| Lemma 2: source/terminal compatibility equivalence | `Trees.compatible_lift_iff`, `Occurrences.terminal_compatibility_iff` | `terminal_compatibility_iff` |
| Lemma 3: pendant score invariance | `Matrix.qScore_pendant` | Same name |
| Lemma 3: covariance under reduction | `Matrix.reduce_pendant` | Same name |
| Lemma 4: literal row and Q formulas, strict forcing | `Force.q_expand_pair`, `q_expand_mixed`, `q_expand_rest`, `forces_expand` | `forces_expand` |
| Lemma 4: exact reverse-reduction formula and bounds | `Matrix.reduce_expand`, `bounded_expand` | Used by metric target |
| Proposition 5: arbitrary schedules, strict metrics and amplitude/length bounds | `Schedule.schedule_realization`, `realizes_pendant_iff`, `amplitude_bound`, `steps_bound`, `strict_metric_realization` | `strict_metric_realization` |

The declaration namespace is `ReachableNJ`; target wrappers use `ReachableNJChallenge`.
Module prefixes in the table describe files, not extra declaration namespaces.

## Exact semantics

- `Tree` is an inductive leaf/node binary tree. `WellFormed` recursively requires
  distinct leaf labels. `Displays` searches actual descendant edge clusters for one
  separating the two quartet pairs. The artificial root can be suppressed.
- `Compatible` quantifies a literal well-formed tree on exactly the profile's taxon set.
  The lift/project equivalence proves both directions and uses the exact leaf-set condition.
- `SideSeparated` means disjoint chosen two-element sides, not a substituted arbitrary
  feasibility predicate. The sufficient direction is proved by constructing two cherries
  and attaching all remaining labels.
- `occurrenceLabel` is the explicit prefix-collapse map in the manuscript. Its taxon
  projection is literal `Prod.fst`; its transition is a concrete two-label absorption.
- `Schedule` stores a finite succession of pairs through bijections of finite label types.
  `Realizes` uses the literal Q comparisons and reduced matrices. Realizability is concluded,
  never assumed as a field of a schedule.

## Formal boundary

The theorem assembling the finite pieces into a named NJMerge run is paper-level glue:
an ordinary sequence of two-label identifications is encoded by the schedule's finite
bijections; silent first-occurrence stages are dropped; each strict minimum passes the
two displayed tests; and `N−n` counts the within-class identifications.

The side-separation criterion's **sufficient direction and witness** are formalized.
Its standard converse, that distinct resolutions on the same four taxa cannot be
displayed simultaneously, is cited elementary tree background in the complexity reduction.
The fixed five-taxon no-instance uses the elementary classification by two disjoint
cherries; its 15 actual unrooted trees are checked independently in Python.

The paper's NP-completeness corollary composes the exact finite reduction with Steel's
classical theorem. Complexity classes, the external NP-hardness reduction, bit-operation
accounting and extraction of the Python implementation are not formalized. The finite
amplitude and step inequalities giving the polynomial bit bound are formalized.

No newly introduced assumption asserts the desired compatibility, Q-order or endpoint.
There are no implementation/Solution admissions or custom axioms. The supplied audit will
reject nonstandard compiled dependencies when it is run after elaboration.
