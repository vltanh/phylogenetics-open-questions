# Formal scope

Lean checks the finite triplet score formulas, graph substitutions and threshold equivalences. The transitive axiom audit includes the Solution and the library. Local Comparator replay accepts the Solution with Lean, NanoDa and verified Con-Ron.

| Paper | Lean declarations in `SpeciesSplit.Main` / `SpeciesSplit.Represented` | Exact boundary |
|---|---|---|
| Lemma 1 | `duplication_triplet`, `mono_cut_identity`, `mono_clone_identity`, `neutral_match_value`, `neutral_penalty_value`, `pair_count_value` | Literal binary-tree recursion, eight Boolean assignments, nine-outcome neutral experiment, actual two-element subsets. |
| Theorem 2 | `profile_signed_cut` | Exact canonical-row score equals constant plus signed edge rows. The collected graph formula appears immediately afterward as an unnumbered interpretation. |
| Theorem 3 | `clone_score_formula`, `aligned_score`, `clone_score_lower`, `clone_alignment_strict`, `default_alignment` | Exact two-copy score and lower bound. |
| Theorem 4 | `default_reduction`, with `proper_of_positive_cut`, `proper_sum_lift` | Finite threshold equivalence for nontrivial colorings. |
| Proposition 5 | `cut_capacity_nonnegative`, `residual_score_identity`, `unary_shift`, `conditional_minimum_lifts` | Exact residual substitution and optimality transfer. Standard max-flow correctness is an external algorithmic ingredient. |
| Theorem 6 | `represented_count_clone`, `structure_count_clone`, `represented_clone_formula`, `represented_small_forces_agreement`, `represented_agrees_formula` | Actual per-species presence and pair counts, clone score, forced agreement below one. |
| Lemma 7 | `ratio_lower`, `ratio_upper`, `represented_threshold_gap` | Both ratio bounds, including zero numerator/denominator cases, and strict rational threshold gap. |
| Theorem 8 | `represented_padding_reduction`, with `padded_card`, `padded_cut_extension`, `padded_cut_bound`, `cutMass_eq_cast`, `polynomial_padding_size` | Threshold equivalence for explicit disjoint-edge padding and an integer cut threshold. |

The manuscript derives the canonical rows from raw triplet trees. It uses the complexity of Simple Max Cut, polynomial encoding bounds and a standard flow algorithm. The exact Python checks compare explicit trees with the row scores and verify the padded cut construction. The model assumes exact neutral probabilities.

See [reproduction instructions](SUBMISSION.md).
