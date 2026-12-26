# Verification scope

The Python checker sums exact rational masses over unordered binary shapes and compares the result with the clade-count recurrence and conditional binomial formula. It compares scores, means, variances and extrema for the marked Sackin family. Its test grid covers rational parameters near the caterpillar endpoint, the uniform and Yule models, the critical model, and positive beta. It enumerates through fourteen leaves.

The Lean library and Solution check the following declarations in `BetaFringesChallenge`.

| Declaration | Statement |
|---|---|
| `splitFour` | The normalized Aldous split law gives the balanced probability at size four. |
| `proper_beta` | Every permitted split has positive probability and each split law has total mass one. |
| `clade_count_bound` | The size of a clade times the number of clades of that size is at most the number of leaves. |
| `balanced_count_bound` | The balanced four-leaf clade count is at most the four-leaf clade count. |
| `probability_and_inverse` | The balanced probability lies in the open inversion domain, and the inverse recovers the model parameter. |
| `coverage_average` | A uniform conditional coverage bound survives averaging over any finite normalized nonnegative law. |

`BetaFringes.OpenGoals` gives statement specifications for the conditional count law, abundance and the moderate-split bound, consistency and the normal limit, the full confidence guarantee, the balance-index property and the moment recurrences. These results have manuscript proofs. The proof of the coverage guarantee applies the finite averaging inequality to the conditional binomial law.

The pinned Lake build, transitive axiom audit, and Comparator checks in Lean, NanoDa and verified Con-Ron apply to Solution. Challenge contains the corresponding expected statements for comparison.
