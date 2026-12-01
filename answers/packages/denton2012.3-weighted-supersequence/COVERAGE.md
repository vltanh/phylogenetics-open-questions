# Exact paper-to-Lean correspondence

The independent Challenge contains the same concrete definitions and exactly the same forty target signatures as the proof library. The generator copies the signatures rather than rewriting them. Solution supplies complete proof terms by applying the corresponding library theorem. Canonical definitions are copied from `Defs`, `PartitionDefs`, `AlignmentDefs`, and `OptimizationDefs`; their inventory and combined SHA-256 are recorded in `definitions.json`. They are **not** Comparator definition holes.

| Paper statement | Formal content |
| --- | --- |
| Lemma 2.1 | Actual iid-assignment normalization; finite sum factorization; compatible observed-component formula; incompatible probability zero; column bound; mixture bound; equality iff compatible observed states are injective. |
| Theorem 3.1 | Actual row subsequence expansion, exact expansion weight, greedy realization and likelihood inequality, all-gap deletion, length bound, finite optimum existence, occurrence-indexed likelihood upper bound, explicit zero-edge dominance, exact threshold equivalence and optimum attainment. |
| Corollary 3.2 | Optimal-word upper bound and actual zero-edge witness; exact uniform weight and monotone threshold equivalence. Existing tree/random-cluster equivalence transfers the finite statements to every tree; binary-SCS NP-completeness and polynomial reduction conventions are cited external background. |
| Corollary 3.3 | Exact existential feasibility equivalence over any common allowed set of normalized nonnegative compositions. |
| Proposition 4.1 | Nonnegative-product saturation, actual site-indexed product bridge, exact optimizer iff, active-partition injectivity certificate, and shared-mixture iff common-partition saturation. |
| Section 5: illustrative calculation | Exact rational K80 value and strict inequality after inserting the two known exponential values; standard K80 transition formula, stationarity and continuity are background. |

## All targets

- `iid_assignment_weights_sum` — Lemma 2.1; proof in `Partition.lean`.
- `partitionMass_factorization` — Lemma 2.1; proof in `Partition.lean`.
- `partitionMass_compatible_formula` — Lemma 2.1; proof in `Partition.lean`.
- `partitionMass_eq_zero_of_incompatible` — Lemma 2.1; proof in `Partition.lean`.
- `partitionMass_le_columnBound` — Lemma 2.1; proof in `Partition.lean`.
- `forestMixture_le_columnBound` — Lemma 2.1; proof in `Partition.lean`.
- `partitionMass_eq_columnBound_iff` — Lemma 2.1; proof in `Partition.lean`.
- `zeroMass_eq_partitionMass` — Lemma 2.1 / equation (4); proof in `Partition.lean`.
- `row_sublist_expand` — Theorem 3.1; proof in `Alignment.lean`.
- `expand_realizes_common` — Theorem 3.1; proof in `Alignment.lean`.
- `wordWeight_expand` — Theorem 3.1; proof in `Alignment.lean`.
- `greedyAlignment_realizes` — Theorem 3.1; proof in `Alignment.lean`.
- `greedyAlignment_weight` — Theorem 3.1; proof in `Alignment.lean`.
- `exists_nonempty_alignment_of_common` — Theorem 3.1; proof in `Alignment.lean`.
- `row_removeGapColumns` — Theorem 3.1: nonempty-column convention; proof in `Alignment.lean`.
- `zeroLikelihood_removeGapColumns` — Theorem 3.1: nonempty-column convention; proof in `Alignment.lean`.
- `removeGapColumns_nonempty` — Theorem 3.1: nonempty-column convention; proof in `Alignment.lean`.
- `expand_length_le` — Theorem 3.1: finite maximum; proof in `Existence.lean`.
- `bounded_common_dominator` — Theorem 3.1: finite maximum; proof in `Existence.lean`.
- `exists_best_common` — Theorem 3.1: finite maximum; proof in `Existence.lean`.
- `exists_optimal_zero_alignment` — Theorem 3.1; proof in `Existence.lean`.
- `zeroLikelihood_le_expand` — Theorem 3.1; proof in `Optimization.lean`.
- `forestLikelihood_le_expand` — Theorem 3.1; proof in `Optimization.lean`.
- `dominating_zero_alignment` — Theorem 3.1; proof in `Optimization.lean`.
- `zero_feasibility_iff` — Theorem 3.1; proof in `Optimization.lean`.
- `optimal_common_witness` — Theorem 3.1; proof in `Optimization.lean`.
- `optimal_common_upper` — Theorem 3.1 / Corollary 3.2; proof in `Optimization.lean`.
- `uniform_wordWeight` — Corollary 3.2; proof in `Optimization.lean`.
- `uniform_threshold` — Corollary 3.2; proof in `Optimization.lean`.
- `uniform_feasibility_iff` — Corollary 3.2; proof in `Optimization.lean`.
- `estimated_composition_feasibility` — Corollary 3.3; proof in `Optimization.lean`.
- `list_product_eq_iff` — Proposition 4.1; proof in `Saturation.lean`.
- `list_attainment_iff` — Proposition 4.1; proof in `Saturation.lean`.
- `forestLikelihoodFrom_indexed` — Proposition 4.1; proof in `Optimality.lean`.
- `indexed_bound_product` — Proposition 4.1; proof in `Optimality.lean`.
- `forest_optimal_iff` — Proposition 4.1; proof in `Optimality.lean`.
- `forestMixture_eq_columnBound_iff` — Proposition 4.1; proof in `Partition.lean`.
- `forest_optimal_certificate` — Proposition 4.1; proof in `Optimality.lean`.
- `shared_saturation_iff` — Proposition 4.1: shared-parameter criterion; proof in `Partition.lean`.
- `k80_counterexample` — Section 5: illustrative calculation; proof in `Optimization.lean`.

## Semantic boundaries

The model is finite and concrete: `partitionMass` sums the actual compatible iid component-label weights; no column bound or alignment witness is assumed. `forestLikelihoodFrom` indexes by column occurrence, so repeated patterns can have different laws. `BestCommon` is a specification used by conditional statements, and `exists_best_common` separately proves it exists for every finite input, including zero composition coordinates and empty strings. No optimum is assumed globally.

Lean represents a nonempty family of `n + 1` rows; each row may be empty. All-gap columns are allowed internally and then removed by exact row/zero-likelihood preservation. Interior-frequency hypotheses are required only for strict injectivity equality certificates. The model-to-tree correspondence, continuous-time endpoints, complexity language/NP-completeness theorem, and standard K80 transition formula are established external mathematics, identified as such in the paper. The reference solver and exhaustive test programs are not extracted formal programs.

The pinned full build passes. All forty original Comparator targets pass NanoDa and Lean default kernels; the enforcing audit checks 219 library/Solution declarations with standard axioms only. All 75 original theorem statements and mathematical definition bodies are preserved. One observed-component membership bridge makes the original definition explicit for proof elaboration. The only `sorry` occurrences are the forty intentional Challenge holes. This formal verification covers the exact equal-input advance; catalogue question `denton2012.3` about potential homology remains open and the contribution is Partial.
