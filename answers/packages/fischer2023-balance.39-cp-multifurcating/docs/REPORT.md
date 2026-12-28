# Proof and verification scope

Fischer, Herbst, Kersting, Kühn and Wicke ask about recursiveness, computation, extrema and the imbalance criteria for the multifurcating rank. Colijn and Plazzotta use the padded binomial sum. Maranca and Rosenberg’s formula in Section 5 removes the unary slots and orders the at-most-`k` trees. Doboli, Maranca and Rosenberg give the unique compressed-rank extremizers and value recurrences in Theorems 4.2 and 4.5 and equations (10) and (11). [Survey question](https://doi.org/10.1007/978-3-031-39800-1_21) · [Rank encodings](https://doi.org/10.1093/sysbio/syx046) · [Compressed rank](https://doi.org/10.1016/j.aam.2023.102612) · [Extremal preprint](https://arxiv.org/abs/2606.28539v1)

| Lean declarations | Scope |
| --- | --- |
| `extremizersAdmissible`, `unrestrictedStar` | The balanced tree and binary caterpillar are legal at the given size and cap. At a sufficient cap the balanced tree is the star, with rank equal to its leaf count. |
| `example_ranks_differ` | At cap three the schemes assign distinct ranks to the three-leaf binary caterpillar. |
| `binomialCost` | The number of multiply-and-divide steps is at most the child-edge bound times the cap. |
| `ordinal_below_epsilon_zero`, `noIntegerOrder` | Every tree ordinal is below the first epsilon number. The ordinal order of stars beneath a fixed caterpillar rules out an integer embedding. |

The manuscript identifies the common order for arbitrary admissible caps, transfers the extremal shapes and imbalance criteria, proves the ordinal lower embedding, and gives the recursive descriptions and numerical and comparison complexity. The executable checker independently enumerates tree shapes, computes the integer ranks and compares the compact identifiers with both schemes. [Manuscript](paper.tex) · [Exact checker](../checks/multifurcating.py)
