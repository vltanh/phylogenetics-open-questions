# Research review for vaniersel2026-class.1

Van Iersel, Jones, Linz and Zeh ask in §6, p. 20 of the preprint for further NP-hard problems that become polynomial on a class of small-parameter cuttable networks. There is no requirement to classify every possible problem. We used their simple binary networks and their cycle definition of cuttability. The publisher metadata gives *Discrete Applied Mathematics* 398 (2027), 76–96. Numbered references below follow the checked online preprint. [Original paper](https://arxiv.org/pdf/2603.07000) · [Journal citation](https://doi.org/10.1016/j.dam.2026.10.022)

## Published outcome

Unrooted Tree-Basedness asks whether the graph has a spanning tree whose leaves are exactly its taxa. This is the same certificate as the spanning tree in the first paragraph of the proof of van Iersel et al., Proposition 7. Their Observation 5(iii) breaks every cycle by deleting one edge per eligible chain. Choosing one distinct edge per port path or cycle gives a matching. After restoring any edges required for connectivity, every endpoint of a still-deleted edge has degree two, so the leaf set is preserved. Thus all 2-cuttable inputs admit support trees.

Francis, Huber and Moulton, Theorem 2, state NP-completeness and give a polynomial-time oracle reduction with one query per cubic input edge. The draft supplies a many-one version using a terminal gadget and their Lemma 4. Their 2019 correction changes their level-5 example. [Theorem 2](https://doi.org/10.1007/s11538-017-0381-3) · [Correction](https://doi.org/10.1007/s11538-018-0530-3)

## Original results and scope

- Section 3, Theorem 4 of van Iersel et al. is general tree-child orientation hardness. Its positive proof, Step 1, puts the root on the pendant edge at the designated leaf, and the negative implication covers all roots. This gives hardness when that edge is part of the input. Their Proposition 7 constructs an orientation using any prescribed bridge. Here the root can also lie inside a blob, provided the input is 4-cuttable. Whether every 3-cuttable network allows every prescribed edge is left open by this proof. [Source theorem and proposition](https://arxiv.org/pdf/2603.07000)
- Equal-leaf Theorem 11 in that source assumes identical query and network leaf sets. Van Iersel, Kelk, Stamoulis, Stougie and Boes, Theorem 1, prove general equal-leaf Unrooted Tree Containment hardness by a many-one reduction from Node Disjoint Paths. Padding nonbridge edges as in Observation 10 of the source, while leaving the query unchanged, keeps every display witness equivalent and proves the partial-leaf hardness. [General containment Theorem 1](https://doi.org/10.1007/s00453-017-0366-5)
- Dempsey et al., Theorem 4.18, give NP-hardness for orchard orientation. Van Iersel et al., Corollary 8, show all 2-cuttable networks are orchard. Schestag and Zeh, §4.3 and Theorem 4.6, give level-based algorithms. The source's Observation 10 permits arbitrarily large level even at fixed cuttability. These results concern other guarantees. [Orchard preprint](https://arxiv.org/pdf/2408.10769v2) · [Level-based algorithms](https://arxiv.org/pdf/2606.31597)
- The all-state repository search found no existing PR for the stable ID or the exact cuttable tractability/orientation claim. A primary literature search for arbitrary prescribed edges found free-root and parameterized orientation work and the cut-edge result above.

## Checks

The prototype was checked at all 362 edges of five synthetic inputs. The checks cover root placement, equality to the subdivided undirected graph, finite binary degrees, acyclicity and the tree-child condition. They also check exact reversal of padding for several core graphs and positive cuttable parameters. The four Lean theorem statements are draft targets for rank acyclicity, prescribed-root existence, support trees and display preservation. Time bounds and complexity reductions are in the manuscript.
