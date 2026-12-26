# Formalization scope

The draft formalizes full components, minimal separators, fill edges, subtree models, legal colors and candidate variables. A group of binary cuts generates state supports by equality of the bits on those cuts. A hull is the minimal connected subtree meeting all its supporting taxa. Mask probabilities are sums over finite Boolean masks with product weights.

| Paper | Lean targets |
| --- | --- |
| Theorem 1 | `separator_description`, `separator_and_ilp_bounds` |
| Corollary 2 | `separator_and_ilp_bounds` |
| Proposition 3 | `grouped_defects` |
| Theorem 4 | `additional_edge_losses`, `loss_probabilities` |
| Exchangeable grouping estimate | `exchangeable_pairs` |
| Proposition 5 | `rectangle_obstruction` and the pair-loss formula |
| Theorem 6 | `cyclic_theta` |

The root–shell probability estimate uses the exchangeable-pair statement together with the lowest-common-ancestor argument in the paper. The rectangle's probability bound uses the pair-loss statement and a union bound. The algorithmic cost follows from counting candidates and testing full components. These applications and the bridge to Gusfield's theorem are given in the manuscript.

Eight draft proofs remain unfinished. Lean compilation and Comparator were deferred. The Python checker independently compares actual separator sets with the two candidate generators and exercises the grouped construction and cyclic-color estimates.
