# Manuscript and Lean correspondence

Lean covers forest calibration, contraction, ordered completion counts, sampling probabilities and finite reweighting. The tree decomposition criterion and its sampling proof are in the manuscript. The Python implementation and running time are outside the formalization.

## Manuscript statements

| Paper statement | Main Lean declarations | Exact objects and scope |
| --- | --- | --- |
| Theorem 1: feasible patterns | `pattern_feasible_iff` | A partition is a Boolean equivalence relation on the actual vertex type. `Reach` is inductively generated undirected connectivity through the edges marked equal. Both directions are proved. |
| Theorem 2: universally feasible graphs | `universal_patterns_iff_forest`, `forest_iff_universal_marginals`, `deterministic_marginals_realizable` | `IsForest` is the no-alternate-path definition: deleting any edge disconnects its endpoints. The marginal statement is proved for arbitrary finite graphs and all probabilities in the unit cube, using deterministic endpoints for necessity. `positive_product_law_iff_forest` also proves the paragraph concerning fully supported independent laws. |
| Lemma 3: uniform finite-fiber lifting | `corrected_fiber_mass`, `corrected_nonnegative`, `corrected_normalized`, `corrected_expectation`, `corrected_unique` | `fiberCount` counts the filtered **actual** finite state space. Normalization, pushforward expectations, nonnegativity and fiber-uniform uniqueness are established. There is no maximum-entropy claim. |
| Theorem 4: calibrated forest prior | `forest_prior_pattern_law`, `forest_prior_nonnegative`, `forest_prior_normalized`, `forest_prior_marginal`, `forest_prior_unique`, `forest_prior_positive` | The map is the actual equality pattern of an actual partition. Its surjectivity follows from the proved forest theorem. Bernoulli normalization and coordinate marginals are proved separately. Endpoint probabilities are included. The full-support theorem assumes strict inequalities. |
| Proposition 5: completion counts and sampling | `weighted_extension_sum`, `completed_cardinality`, `actual_completion_uniform`, `actual_completion_normalized`; `history_cardinality`, `unrank_completion_bijective`, `rank_old_interval`, `rank_new_interval`, `sequential_mass_uniform` | The main count and sampler theorems concern actual final partitions, their restriction to an arbitrary prefix, and explicit inequalities on every parent edge. The history/rank results additionally prove the old/new interval representation and a finite rank bijection. All vertex counts and orders are unrestricted. |
| Theorem 6 (conditional weights) | `recalibrate_nonnegative`, `recalibrate_law_iff`, `recalibrate_normalized`, `recalibrate_unique` | Base weights are finite and nonnegative. A multiplier is constant on each fiber. The prescribed law must give zero mass to every zero-weight fiber. |
| Theorem 7 (bag laws) | Manuscript proof | Exact rational checks exercise gluing. No Lean target covers tree decomposition. |

The one-step graph bridge is explicit. `extensionEquiv` classifies every extension
of a Boolean partition to one new vertex as joining exactly one existing quotient
block or creating a singleton. `blockCount_new` and `blockCount_join` prove the
number of blocks after each choice. `admissibleExtensionEquiv` removes exactly the
parent's block at a nonroot. `completedStepEquiv` restricts an actual final partition
to the next prefix and proves the inverse reconstruction. The recurrence is then
derived by finite counting. Its combinatorial meaning is not an assumption.

## Contraction and conventional representations

`contractionEquiv` is an explicit bijection from the original equality-pattern
fiber to the proper partitions of the quotient by equal-edge connected components.
`fiber_count_contraction` identifies the prior denominator with that quotient
count. The proof uses Mathlib's standard equivalence-relation correspondence,
with an explicitly proved formula on represented vertices.

`ForestOrder` represents a supplied parent-before-child order: each new vertex is
fresh, and has either no earlier neighbor or its specified parent. This is exactly
the input in Proposition 5. Choosing roots and obtaining such an order for a finite
forest is the elementary graph preprocessing explained on paper. The Python
union-find/traversal implementation is independently tested, not extracted Lean
code. Its operational execution and runtime are not kernel-certified.

The O(v²) arithmetic-operation and storage analysis is the manuscript's explicit
count of table entries and scans in the supplied implementation. No bit-complexity
bound is claimed. Lean proves the finite recurrence, actual completion counts and
exact sampling probabilities, rather than a formal machine-cost semantics for
Python. The integer rank intervals themselves are explicit recursive finite-sum
and finite-product equivalences, not a black-box existence of a finite bijection.

The inclusion-exclusion/graphical Bell formulas are cited classical background,
not assumptions of any new target. `tree_completion_shift` and
`tree_completion_count` prove the displayed shift to the ordinary restricted-growth
recurrence. Identification with the conventional Bell sequence is the elementary
partition interpretation explained in the paper. No claim is made that this
package formalizes the separate cited graphical-Bell literature in full.

## Independent Challenge and Solution

Run `python scripts/prepare.py` to regenerate the independent files. The Challenge
contains the same finite objects and model definitions as the library. The
Solution does not import the Challenge or the library. It replays the proofs in
the Challenge namespace. Definitions do not assume calibration, graph feasibility,
completion counts or uniformity. Definitions using quotient well-definedness and
equivalence inverse proofs retain their complete supporting proofs.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.
