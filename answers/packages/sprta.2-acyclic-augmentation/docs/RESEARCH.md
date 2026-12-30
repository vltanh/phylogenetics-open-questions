# Placement support and rooted networks

[De Maio, Ly-Trong, Martin, Minh and Goldman](https://doi.org/10.1038/s41586-025-09567-x) propose using alternative SPRTA placements to summarize phylogenetic trees in the Discussion, page 478. Their [Methods and Figure 1](https://pmc.ncbi.nlm.nih.gov/articles/PMC12611777/) describe moving a whole rooted descendant subtree, retaining the remainder of the topology, and comparing the likelihoods within the search for that branch. A placement can move an internal clade. A summary limited to mobile tips would miss those cases.

## From a record to a move

The [MAPLE documentation](https://github.com/NicolaDM/MAPLE#sprta) describes alternative placements as network information. In the [MAPLE 0.7.6 writer](https://github.com/NicolaDM/MAPLE/blob/main/MAPLEv0.7.6.py#L12167-L12220), `defineSupportedNodes` reverses the alternatives so they can be queried by destination. The [row formatter](https://github.com/NicolaDM/MAPLE/blob/main/MAPLEv0.7.6.py#L11202-L11244) encodes them as comma-separated name and support pairs. The reader uses the row as the destination branch and each listed name as the moved branch. When a group of identical sequences is represented by a clade, the clade name must identify that incoming branch in the Newick tree. Branch names with list separators need unambiguous remapping in both inputs.

[IQ-TREE](https://iqtree.github.io/doc/Command-Reference) offers SPRTA output through CMAPLE. The packaged parser targets the labelled Newick and MAPLE table fields in the example. The mathematics takes a rooted binary topology and a list of legal placements independent of file format.

Each branch search has its own normalization. Thresholds and comparisons with the current placement therefore select individual alternatives. The summary stores each score on a move index. Duplicate displayed topologies may have different witnesses. Multiplying scores across branches does not give a calibrated distribution on trees.

## Related graph problems

[Francis and Steel](https://doi.org/10.1093/sysbio/syv037) characterize tree-based networks using spanning support trees. [Bordewich and Semple](https://arxiv.org/abs/1707.08274) study universal networks with every rooted binary tree as a base. [Döcker, Linz and Semple](https://doi.org/10.1016/j.aam.2023.102595) analyze hypercubes in display sets. Here each move has its own scored arc, the backbone has a spanning support tree and the designated switches realize the requested placements. Additional switchings can produce trees outside the request.

[Cao, Zhu and Nakhleh](https://doi.org/10.4230/LIPIcs.WABI.2019.21) study inference by augmenting a tree under deep-coalescence and pseudolikelihood objectives. [Van Iersel, Moulton, de Swart and Wu](https://doi.org/10.1007/s11538-017-0275-4) give a related feedback arc reduction for compatible binets. For prescribed direct attachment points, [Karp's feedback arc set problem](https://doi.org/10.1007/978-1-4684-2001-2_9) supplies the classical complexity premise. The weight-preserving correspondence concerns supplied scores. Realizability of arbitrary scores as likelihoods from a common alignment lies outside the reduction.

The lower tree construction allows auxiliary links. A fixed direct-port optimizer instead preserves the given positions. Its hardness does not limit construction of a network displaying individual alternatives. A separate objective would be to minimize extra reticulations or exclude every unrequested topology.
