# Proof and verification scope

Habib and To compare treerank with graph treewidth in Section 6. Treerank is a minimum over positive fitting networks. The manuscript also minimizes treewidth over witnesses, including the moralized and tree-based variants. Van Iersel, Kelk and Mnich give the universal ladder, optimal level and minimum size for the full triplet table. Markin, Vijendran and Eulenstein study width bounds on a supplied network with known level. [Question](https://doi.org/10.1142/S0219720012500138) · [Universal ladder](https://doi.org/10.1142/S0219720009004308) · [Width bounds](https://arxiv.org/abs/2411.13380)

| Lean declaration | Scope |
|---|---|
| `edge_count`, `edge_card_bound_forces_tree` | The arc count is the vertex count minus one plus the number of reticulations. The forest edge bound forces indegree at most one. |
| `moral_bags_cover_raw` | A valid moral decomposition also covers the raw edges. |
| `edge_requires_positive_width`, `nontrivial_network_requires_positive_width` | An edge forces a bag of size at least two. A legal network on at least two taxa has an arc leaving the root. |

The manuscript constructs the ladder tree and path decompositions and derives the width dichotomy from these certificates and the forest criterion. The checker reconstructs the moral edges, tests bag coverage and connectedness, traverses the explicit switchings, and compares the triplet solver with exhaustive binary-tree profiles.
