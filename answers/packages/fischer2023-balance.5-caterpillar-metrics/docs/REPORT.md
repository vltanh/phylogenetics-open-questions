# Proof and verification scope

Fischer, Herbst, Kersting, Kühn and Wicke ask whether distances from trees to the caterpillar define balance or imbalance indices. The root-rank conclusion follows from Rosenberg’s published extrema. The node-label metrics use rooted binary shapes. The rooted partition and triplet formulas apply to unary-free rooted trees, with distance minimized over relative leaf bijections. [Survey question](https://doi.org/10.1007/978-3-031-39800-1_28) · [Balance criteria](https://doi.org/10.1007/978-3-031-39800-1_4) · [Rank extrema](https://doi.org/10.1016/j.dam.2020.11.021)

| Lean declarations | Scope |
| --- | --- |
| `rootRankIdentity` | The caterpillar’s root rank is maximal, giving the subtraction formula for absolute root-rank distance. |
| `absolute_cherry_bound`, `tiedEight` | A universal upper bound from the shared cherry and distinct eight-leaf maximizers. |
| `multiplicityBound`, `histogram_cross_bound`, `perfect_multiplicity` | Squared multiplicity, the daughter cross term and sharpness for perfect trees. |
| `binary_height_capacity`, `rootSuppression` | Binary height capacity with equality and the common four-leaf unrooted split. |
| `mixed_agreement_bound`, `mixed_agreement_attained`, `binary_split_half`, `binary_local_triplets` | Two-block agreement, attaining interleaving, and the sharp half bound and equality for the binary local triplet sum. |

The manuscript proves the full largest-fringe distance formula, the sharp Euclidean distance and equality cases, the rooted partition optimum and degree-excess extremum, and the passage from local triplet sums to globally optimal labellings. The checker enumerates binary and multifurcating shapes and computes independent labelling optima for the small cases. [Manuscript](paper.tex) · [Exact checker](../checks/caterpillar.py)
