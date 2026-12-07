# Formal scope

| Manuscript | Lean declaration |
| --- | --- |
| Section 2, complementary pairs have distinct and disjoint endpoints | `HaplotypeRounding.complement_matching` |
| Lemma 1, bound on the sum of the two failure probabilities for padded pair weights | `HaplotypeRounding.row_failure_bound` |
| Theorem 2, one conditional decision preserves or decreases its expected potential | `HaplotypeRounding.conditional_repair` |
| Theorem 2, conversion of the repair budget to the combined ratio using the cited density bound | `HaplotypeRounding.combined_bound` |
| Corollary 3, exact hard-class factor from the combined ratio | `HaplotypeRounding.hard_case_bound` |
| Section 3, construction of a common haplotype and mates with cost at most the group size plus one | `HaplotypeRounding.compatible_group_budget` |
| Proposition 5, clique coverage, strict size decrease and the recursion measure | `HaplotypeRounding.split_largest_group` |
| Theorem 4, conversion of the descending-group count to the total budget | `HaplotypeRounding.grouping_bound` |

The pair matching and clique results use finite genotype sets and the manuscript's bit-level compatibility relation. The probability lemma takes a padded finite array and bounds the sum of its two product expressions by `phi`, including saturated weights. The conditional-expectation inequality takes the two branch potentials. The ratio lemmas take the cited density and the relevant repair or group-count bound as hypotheses.

The manuscript proves the padding and independence steps, conditional rounding and repair algorithm, descending-group count, runtime, and asymptotic ratios. The approximation uses exact optimization of the explicit pair LP. The executable rounds a supplied rational certificate and runs the grouping algorithm directly. The formalization covers the displayed finite and arithmetic results.
