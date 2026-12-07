# Proof and verification scope

Moulton and Wu pose data-driven reconstruction in Section 6. Their recognition theorem starts with a given network. Huson and Cetinkaya's consensus outline builds a planar representation of selected circular splits. The manuscript's output is a binary rooted network whose switchings display the supported observations. Miyaji et al.'s submitted preprint provides the fresh-apex test for terminal planarity in the unary-stem convention. [Original question](https://doi.org/10.1109/TCBB.2022.3185670) · [Consensus outlines](https://doi.org/10.3389/fbinf.2023.1155286) · [Terminal planarity preprint](https://arxiv.org/abs/2603.16657)

| Lean declaration | Scope |
|---|---|
| `outer_iff_nonbetweenness`, `source_order_reduction` | A rooted triplet permits either extreme position for its outgroup. The pair of requested resolutions expresses the designated middle constraint. |
| `interval_iff_permitted_triplets` | A clade is an interval in an injective taxon order exactly when its inside pairs and outside outgroups satisfy nonbetweenness. |
| `outgroup_charge`, `total_loss_by_outgroup` | Each violated request is charged at the unique outgroup when the other leaves occupy opposite sides of its position. |
| `captured_monotone`, `weighted_order_threshold` | The finite nonnegative weight objective transfers in both directions under the network boundary-order and ordered realization premises. |

The manuscript proves the interval-network drawing and routing, the boundary-order necessity, the complexity reduction and the subset optimization. The checker compares tree routes and geometry against actual constructed graphs, and compares weighted optimization against permutation enumeration.

The published yeast table with SHA-256 `e4220b31d18fa9cb11694d0c53a9edd79aa28165cb5b037b93a4d49e3c83f18a` gives optimum score 1,302 out of 1,330. Run the C++ solver and `python checks/obstructions.py level2yeasts_triplets.txt` on that input to check the empirical optimum, the feasible four-taxon restrictions, and the disjoint five-taxon obstructions. [Authors' triplet table](https://skelk.sdf-eu.org/binary/examples/yeast/level2yeasts_triplets.txt)
