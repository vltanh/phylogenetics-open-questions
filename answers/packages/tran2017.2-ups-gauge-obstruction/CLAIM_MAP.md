# Paper/Lean correspondence

Every numbered paper result is matched to literal scoring/alignment definitions in `lean/UPSGauge/Main.lean`. The alphabet, words, column lists and finite families are unrestricted; the explicit ranking witness has three-residue words.

| Paper | Main declarations |
|---|---|
| NW model and attainment | `score_le_optimum`, `nw_attained` |
| Theorem 1, coordinate equivalence | `score_gauge`, `nw_gauge`, `partitionTerms_gauge`, `score_order_gauge`, `weighted_order_gauge` |
| Theorem 2, strict positive-denominator reversal | `witness_rows`, `witness_base_values`, `witness_conventional_signs`, `witness_positive_optima`, `witness_ups_values`, `strict_gauge_reversal`, `witness_true_gap`, `witness_true_preference`, `witness_msa_valid`, `witness_msa_ups_values`, `witness_msa_strict_reversal`, `witness_msa_true_gap` |
| Theorem 3, nonpositive branch and finite-family collapse | `partition_bound`, `nonpositive_branch_skipped`, `ups_nonpositive`, `exists_flat_finite_family`, `family_zero_of_pair_zero` |
| Proposition 4, padding sensitivity | `witness_padding_changes_ups` |
| Theorem 5, projected repair and exact certification class | `projectedDeficit_nonnegative`, `projectedDeficit_bounds`, `projectedDeficit_regret_bounds`, `projectedDeficit_zero_iff`, `projectedDeficit_certifies_iff`, `projectedDeficit_gauge`, `projectedDeficit_projection`, `projectedDeficit_blank_insert`, `witness_repaired_values` |
| Ordinary-regret comparison | `regret_nonnegative`, `regret_zero_iff`, `regret_gauge`, `regret_projection`, `regret_order` |

The multiple-alignment mean is a list mean over its actual pairwise projections. Weighted SP claims quantify an arbitrary finite indexing set of such projections, with fixed emitted words. Finite-family collapse quantifies every column list emitting one of the specified input pairs; it is stronger than requiring those lists to arise together in an MSA.

The optional arbitrary-row-count numerical lift in `verify.py` is an implementation check only and is not an additional paper theorem. No unformalized combinatorial row-count claim is advertised as proved.

Prototype machine-cost complexity, biological homology, biological accuracy, historical software behavior, source authors' unstated gap convention, and publication priority are outside the formal claims. The standard table reuse note is implementation documentation, not a new numbered theorem.
