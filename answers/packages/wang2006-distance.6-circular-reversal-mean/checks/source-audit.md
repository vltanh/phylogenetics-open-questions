# Source and prior work

| Work | Location and scope |
| --- | --- |
| [Wang et al., Distance-Based Genome Rearrangement Phylogeny](https://doi.org/10.1007/s00239-005-0216-y) | Methods, pp. 474–475, specifies single circular signed orders modulo rotation and global reverse complement, with uniformly chosen inversion endpoints. The Appendix, pp. 481–482, asks for the mean after a fixed count of random inversions and fits EDE in equations (1)–(3). |
| [Eriksen and Hultman](https://doi.org/10.1016/S0196-8858(03)00054-X) | §2 defines the same circular signed model and states the exact reversal-distance formula including hurdles and fortresses. §§3–4 derive an exact character sum for unsigned random transpositions and use it as an approximation for the reversal walk. |
| [Berestycki and Durrett](https://arxiv.org/abs/math/0403259) | §2 and Theorem 3 relate the transposition time scale to a random graph and discuss the application to the breakpoint-cycle approximation for reversals. The cycle lower bound used here is distinct from assuming the hurdle correction vanishes. |
| [Jamshidpey and Sankoff](https://doi.org/10.1186/1471-2105-14-S15-S7) | Definitions and Theorem 2 analyze the full reversal distance of a rate-one Poisson signed permutation walk, with its leading random-graph scale and control of hurdles. This is a limiting profile and does not give the finite-step coefficients. |
| [Székely and Yang](https://pmc.ncbi.nlm.nih.gov/articles/PMC2830668/) | Results for uniformly sampled signed orders; this distribution differs from the walk after a fixed finite number of reversals. |

Repository searches and GitHub searches across open and closed pull requests for the stable ID, expected reversal distance, and breakpoint-graph reversal work found no earlier question-specific answer. This package uses the \(\binom n2\) nonidentity choices obtained by choosing two distinct circular gaps. Each choice is equivalent to the linear interval that avoids the fixed anchor. It does not replace the circular walk by an unanchored linear walk on \(n\) genes.
