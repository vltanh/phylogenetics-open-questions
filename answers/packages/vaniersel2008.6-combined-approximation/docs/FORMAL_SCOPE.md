# Formal scope

| Paper | Lean declaration |
| --- | --- |
| Section 2 complementary pairs | complement_matching |
| Lemma 1 | row_failure_bound |
| Theorem 2, conditional rounding and repair | conditional_repair |
| Theorem 2, combined bound | combined_bound |
| Corollary 3, hard class | hard_case_bound |
| Proposition 5 | split_largest_group |
| Theorem 4 | grouping_bound |

The draft uses finite sets of genotypes, the actual complementary relation and the original pair LP constraints. Pair orientations use the first heterozygous column. The expected-potential definition is the product formula from the proof. The hard-class target states the approximation inequality. The cited hardness and density bounds, polynomial rational LP optimization, running time, and asymptotic estimates are described in the paper.

The grouping target specifies that no remaining compatible group has the just-processed size, independently of group tie choices. The split target states the branch measure used in the running-time proof. All seven Lean proofs are placeholders. Lean elaboration, kernel checking and Comparator were deferred.
