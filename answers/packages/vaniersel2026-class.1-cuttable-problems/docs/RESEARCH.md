# Source and verification scope

Van Iersel, Jones, Linz and Zeh ask in Section 6 for other NP-hard problems that become polynomial on q-cuttable networks for small q. Their Definition 1 uses simple connected binary networks. A cycle must contain a chain of q consecutive vertices incident to bridges. The journal citation is *Discrete Applied Mathematics* 398 (2027), pp. 76 to 96. The theorem numbers follow the preprint. [Source preprint](https://arxiv.org/pdf/2603.07000) · [Journal citation](https://doi.org/10.1016/j.dam.2026.10.022)

## Support trees

Unrooted Tree-Basedness asks whether the network has a spanning tree whose leaves are exactly its taxa. Proposition 7 of van Iersel et al. constructs such a tree on 2-cuttable networks. The eligible chains break every cycle. Extending the forced forest retains every bridge. A bridge endpoint cannot lose both its incident nonbridge edges in a spanning tree. Francis, Huber and Moulton Theorem 2 gives unrestricted hardness by a polynomial-time oracle reduction. Their correction concerns Figure 4. [Proposition 7](https://arxiv.org/pdf/2603.07000) · [Theorem 2](https://doi.org/10.1007/s11538-017-0381-3) · [Correction](https://doi.org/10.1007/s11538-018-0530-3)

## Manuscript and checks

For prescribed-root orientation, the interior chain cuts hit every cycle and avoid the chosen root edge. Within each blob the cuts separate the possible reticulation heads. The spanning tree reaches each downstream blob at its bridge endpoint, so the rank orientation directs any additional edge there away from the entry. This excludes reticulation stacks and sibling reticulations. Step 1 of Theorem 4 in the source uses a prescribed pendant edge, so its positive and negative reduction implications also give hardness for prescribed-edge orientation. [Theorems 4 and 6 and Proposition 7](https://arxiv.org/pdf/2603.07000)

The draft's many-one support-tree reduction uses a terminal gadget in which every pair of terminals has a spanning path through a prescribed edge. A Hamiltonian cycle crosses the gadget boundary in exactly two places and contracts to a Hamiltonian cycle in the original cubic graph. Splitting the prescribed edge with the two labelled leaf attachments yields the support path of the published Lemma 4. [Lemma 4 and Theorem 2](https://doi.org/10.1007/s11538-017-0381-3)

The source's Theorem 11 concerns equal leaf sets. For the partial-leaf variant, the draft pads each nonbridge edge with new bridge-adjacent ports and retains the original query. Fresh leaves cannot occur in a display witness, and each used fresh port has degree two in the witness. Expanding edges and suppressing these ports transfer witnesses in both directions. [Equal-leaf polynomial result](https://arxiv.org/pdf/2603.07000) · [Unrestricted containment hardness](https://doi.org/10.1007/s00453-017-0366-5)

The executable checks cover each edge of the synthetic fixtures, including a root on the middle edge of a chain and a bridge between blobs. They check the directed graph, binary degrees, acyclicity, tree-child condition, padding inversion and the two-leaf reduction on Hamiltonian and non-Hamiltonian examples. The proofs and running-time analysis are in the manuscript.
