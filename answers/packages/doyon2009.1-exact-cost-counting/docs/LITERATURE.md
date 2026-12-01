# Literature and scope audit

Catalogue question: `doyon2009.1`; checked at work commencement as theoretical and open, with no draft directory.

## Original question

Doyon, Chauve and Hamel, *Space of Gene/Species Trees Reconciliations and Parsimonious Models*, Journal of Computational Biology **16** (2009), 1399–1418, DOI [10.1089/cmb.2009.0095](https://doi.org/10.1089/cmb.2009.0095).

The [author manuscript](https://www.cecm.sfu.ca/~cchauve/Publications/JCB_RCG08_2.pdf) is the primary source. Definition 1 on printed p. 1401 uses species **cells**, namely vertices and edges. The duplication statistic counts gene vertices sent to edges. The loss statistic counts intervening species vertices along gene-parent/child transitions. The conclusion on p. 1417 distinguishes the already available enumeration algorithms for all three costs from counting suboptimal reconciliations, for which the paper supplies only a duplication-cost algorithm. The abstract alone obscures this distinction.

The present work addresses this precise fixed-gene-tree counting task. Its main method is coefficient propagation in the original root-conditioned dynamic program, with polynomial degrees bounded by the input tree sizes. The counting algorithm is a standard sum–product construction specialized and verified for this model; novelty should be assessed at that concrete level.

## Later work checked

* Wu and Zhang, *Structural properties of the reconciliation space and their applications in enumerating nearly-optimal reconciliations between a gene tree and a species tree*, BMC Bioinformatics **12** Suppl. 9 (2011), S7, DOI [10.1186/1471-2105-12-S9-S7](https://doi.org/10.1186/1471-2105-12-S9-S7). Characterizes optimum and nearly optimum mapping spaces and supplies enumeration algorithms. It is relevant prior work, not a paper about obtaining the entire loss-cost histogram without enumeration.
* Doyon, Hamel and Chauve, *An Efficient Method for Exploring the Space of Gene Tree/Species Tree Reconciliations in a Probabilistic Framework*, IEEE/ACM TCBB **9** (2012), 26–39, DOI [10.1109/TCBB.2011.64](https://doi.org/10.1109/TCBB.2011.64); [author technical report](https://www.cecm.sfu.ca/~cchauve/Publications/LIRMM_RR-10002.pdf). Explores reconciliations and their posterior scores. The retrieved material does not provide a polynomial algorithm for the finite loss-budget count posed in the 2009 conclusion.
* *Counting and sampling gene family evolutionary histories in the duplication-loss and duplication-loss-transfer models*, Journal of Mathematical Biology (2020), DOI [10.1007/s00285-019-01465-x](https://doi.org/10.1007/s00285-019-01465-x). Uses grammars and generating functions to count histories when the gene tree is not specified in advance. This is a different enumeration object. It also places fixed-tree reconciliation counting within the broader dynamic-programming tradition.

* Libeskind-Hadas, Wu, Bansal and Kellis, *Pareto-optimal phylogenetic tree reconciliation*, Bioinformatics **30** (2014), i87–i95, DOI [10.1093/bioinformatics/btu289](https://doi.org/10.1093/bioinformatics/btu289). Their event-vector DP also counts reconciliations for each retained Pareto vector. This is an important precursor. The present count retains dominated vectors as well, because they occur in non-optimal budget queries; this distinction is the scope of the counting target, not evidence that the general DP idea is new.

## Limits of the claim

The mathematical counting identity is complete for the supplied finite binary cell-mapping model. It does not infer gene trees, infer a species tree, justify particular birth/death probabilities, count unobserved extinct-only lineages, or identify biological histories that a cell map deliberately forgets. No claim is made that coefficient propagation is a new general algorithmic idea or that all related counting problems were previously open. This audit is not an exhaustive bibliographic proof of novelty.
