# Proof and verification scope

Huber, Moulton and Spillner ask about extensions of their set-pair encoding to other network classes. Cardona, Rosselló and Valiente give tree-child multiset injectivity. The reduced support feasibility characterization appears in the preprint of Fuentes, Moulton, Huber and Pons. Expanding-cover criteria characterize tree-child and normal networks in a separate representation. [Original question](https://doi.org/10.7155/jgaa.00633) · [Path multiplicities](https://doi.org/10.1109/TCBB.2007.70270) · [Reduced support test](https://arxiv.org/abs/2609.25177v1) · [Expanding covers](https://doi.org/10.1007/s00285-024-02075-y)

| Lean declaration | Scope |
|---|---|
| `elementary_path_step` | The path count at a vertex with a unique child equals the child's count with one fewer step available. |
| `generator_bounds`, `directed_bridge` | The degree sum gives the bounded generator size. Removing a directed bridge leaves the root and a named leaf on the respective sides. |
| `name_injective` | The paired numerical vertex identifiers distinguish their three components. |
| `theta_multiplicity`, `branch_factors_at_three`, `two_taxon_coefficient_even`, `two_taxon_coefficient_odd` | The local rank formula and the two-leaf coefficient give the stated exact values. |

The manuscript proves the tree-child support lift, the split-code bijection, its full rank formula, and the nonbinary, directed and leafless-branch extensions. The executable validates the binary unrooted code and expands a supplied reduced tree-child witness. The checks enumerate small graphs directly, compare finite local orbits, recover long serial diamond chains, and recompute path vectors with their multiplicities. The published binary counts recovered by the checker use the three-bridge convention. [Bouvel, Gambette and Mansouri, Table 2](https://doi.org/10.1007/s00285-020-01543-5)
