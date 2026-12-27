# Sources and scope

## Score and question

Martin Frohn's [SSRN preprint](https://doi.org/10.2139/ssrn.7070483), Section 6, page 18, lines 476 to 490, asks about the connection to metric labeling. The [arXiv text](https://arxiv.org/pdf/2606.26919) places the discussion on page 26. Proposition 1 on page 5 gives the objective over sets of states for rooted binary networks. The root has one state and leaves have their observed singletons. Nonroot capacities sum parental cardinalities, while the charge uses the parental union. Empty internal sets are permitted. A path through single-parent children to an observed leaf forces nonemptiness on tree-child networks.

The [author manuscript of van Iersel, Jones and Scornavacca](https://leovaniersel.wordpress.com/wp-content/uploads/2017/12/improved_parsimony_networks.pdf), Theorem 1, supplies the published identification with the Hamming score over parental trees. See the [journal article](https://doi.org/10.1093/sysbio/syx094). The formal development takes this lineage formulation as its starting point. It does not reconstruct an embedded parental tree. The question about changing the biological transition metric is separate.

Frohn's Formulation 1 eliminates leaf membership variables and bounds the root size by one. The paper here uses equality at the root, as in Proposition 1, and keeps leaf membership variables with explicit pins. Introduction bits need only a lower bound since minimizing their sum chooses precisely the missing states. These are integer constructions. No property of the LP relaxation is required.

## Metric and cut formulations

[Kleinberg and Tardos, Section 1.2](https://www.cs.cornell.edu/home/kleinber/focs99-mrf.pdf) give the assignment and weighted separation terms. The uniform construction uses ordinary nonnegative costs on a common three-label set. It encodes membership, changes, slack bits and path interiors. The cost correspondence includes an instance-dependent additive shift, so the approximation factor of a metric-labeling algorithm cannot be transferred by simply subtracting the shift.

[The multiterminal cut result of Dahlhaus et al.](https://doi.org/10.1137/S0097539792225297) provides context for using a third label. The path inequality, translated square costs and exact projection threshold in this paper have direct proofs. They do not require a hardness reduction.

In Appendix A.2, Lemma 7 of the [van Iersel et al. manuscript](https://leovaniersel.wordpress.com/wp-content/uploads/2017/12/improved_parsimony_networks.pdf), the reduction from Tree-Influenced Bipartition uses a reticulation above a cherry with different states. Its preference for distinct parental states is the mixed case of the binary boundary table. Here the inputs to a table can be any pair of states and the pendant subtree can have arbitrary shape. Pure binary subtrees can attenuate an adjacent tree interaction. Mixed ones can cancel it, so signs must be computed after aggregation.

[Kolmogorov and Zabih, Theorems 4.1 and 6.1](https://www.robots.ox.ac.uk/~cvrg/trinity2005/kolmogorov_zabih_pami04.pdf) describe binary regularity and graph representability. The signed test concerns equality for each assignment to retained variables, with one fixed flip per vertex and minimization over auxiliary binary labels. The two-label obstruction has this specific scope. A three-label graph can represent each signed edge by local paths and unary costs.

[Guo et al., Section 3](https://csaws.cs.technion.ac.il/~hadas/Seminar/Papers/Compression_based_algs.pdf) give an iterative compression algorithm for edge bipartization. Subdivision of positive edges translates the minimum balancing deletion size to this problem. The executable uses compression directly on signed prefixes by minimizing the number of violated sign constraints with the pinning solver.
