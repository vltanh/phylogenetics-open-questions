# Lean scope

| Declaration in `ContinuousLikelihoodSolution` | Manuscript correspondence |
| --- | --- |
| `rounded_row_dominates` | Section 4, ceiling and renormalization give a valid stochastic row and pointwise domination |
| `likelihood_factors_dominate` | Section 4, the product envelope persists after summing over hidden assignments |
| `probability_determinant_lipschitz` | Lemma 2, entrywise errors bound determinant error |
| `separated_log_determinants` | Lemma 2, logarithmic stability for determinants separated from zero |
| `affinity_upper_bound` | Section 4, total variation controls affinity |
| `continuous_likelihood_union_bound` | Theorem 1, a finite separated envelope bounds the competitive probability |
| `continuous_likelihood_supremum_union_bound` | Theorem 1, an unattained likelihood supremum satisfies the same bound |

The probability bounds apply to candidate probability laws and require an envelope by separated probability laws. The tree-quartet determinacy, reconstruction of additivity on nonsingular quartet paths, and the topology-wise envelope count are proved in the [manuscript](paper.pdf). The Lean library proves the finite numeric and probabilistic steps, including the supremum case without an attainment hypothesis.
