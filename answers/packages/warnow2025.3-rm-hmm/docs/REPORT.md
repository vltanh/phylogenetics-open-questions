# Manuscript and Lean statement map

| Manuscript | Declaration | Open work |
| --- | --- | --- |
| Theorem 1 | `RMNetworkChallenge.blockIdentifies` | Formalize Francis–Moulton switchings and distinct spanning trees, positive tree-metric uniqueness, and the state count and law identification of Alexandrovich–Holzmann–Leister. Prove the common scale and diagonal-entry reconstruction. |
| Section 3, candidate enumeration | `RMNetworkChallenge.finiteCandidates` | Count vertices and reticulations in the degree-coded graph, transport valid networks to bounded encodings, and enumerate them. |
| Theorem 2, statistical consistency | `RMNetworkChallenge.gridConsistent` | Give the overlapping-window covariance bound, compact positive separation and quantitative grid approximation, then prove convergence of the finite success mass. |
| Theorem 2, evaluation count | `RMNetworkChallenge.evaluationBound` | Prove the product bound on topology, stage and grid-pair evaluations. The manuscript gives the bit cost of a fixed-dimensional evaluation. |

The formal draft uses directed arc sets on $2n+2r-1$ vertices. The parent
map names the two incoming arcs at every named reticulation. Each switching
keeps every vertex and removes the unselected incoming arc. The law sums
over every internal state assignment and takes the uniform sum over the
initial hidden switching. Two candidate records are compared up to
directed isomorphism preserving leaf labels, regardless of vertex names,
parent order or reticulation indices. The observation alphabet consists
of complete leaf patterns. Grid probabilities are exact reals in the
statements, restricted to rational coordinates by an explicit grid.

There are four unfinished library proofs. The Challenge contains its
four intentional holes. The exact checks cover elementary formulas.
No Lean elaboration, kernel verification, Comparator or independent
statement check is recorded.
