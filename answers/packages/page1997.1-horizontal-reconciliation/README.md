# Horizontal transmission in gene tree reconciliation

## Page and Charleston’s request

The reconciled-tree method embeds a gene tree in a species tree and scores the required duplications and losses. The closing paragraph names horizontal gene transfer and introgression as examples of transmission excluded by its vertical-only assumption. The request is to let a reconciliation account for horizontal histories. Both examples now have explicit models. [Page and Charleston (1997), Summary, p. 239](https://best.phylolab.net/papers/1997Page_Charleston.pdf#page=9).

## Duplication, transfer and loss on a dated tree

Doyon et al. take a rooted binary gene tree $G$, a dated rooted binary species tree $S$, the assignment of gene leaves to species, and event costs. A duplication leaves both descendant gene lineages on the same species branch. At a transfer, one descendant stays in the donor and the other enters a contemporaneous recipient on a different branch. An additional donor loss is available when the observed genealogy continues through the recipient alone. Their Fig. 4 depicts the cross-branch event and its transfer–loss case. The completed gene tree includes lost lineages, and restricting it to the surviving leaves recovers $G$. [Doyon et al. (2010), Definitions 1 and 3, Figs. 2 and 4](https://doi.org/10.1007/978-3-642-16181-0_9).

The algorithm subdivides $S$ into a time-sliced tree $S'$ so that a candidate recipient lies in the same time slice as the donor. It minimizes the additive cost of duplications, transfers and losses. Backtracking recovers a dated reconciliation. Theorem 1 gives $\Theta(|S'|\,|G|)$ time and space. This gives both parts of the original vertical method, a score and an embedding, with horizontal transfer allowed. [Doyon et al. (2010), Definition 2, Algorithm 1 and Theorem 1](https://doi.org/10.1007/978-3-642-16181-0_9).

## Episodic introgression in a species network

A reticulation lets a gene lineage trace back to either parental population. Yu et al. compute the probability of a supplied gene-tree topology by summing over valid allele mappings and their coalescent histories on a binary species network. Different alleles may use different parental routes, and their coalescent histories respect the shared population branches. The input to the likelihood is a collection of gene-tree topologies. [Yu, Degnan and Nakhleh (2012), Materials and Methods, Eq. (3) and Fig. 1](https://doi.org/10.1371/journal.pgen.1002660).

Flouri et al. give explicit examples of directional and bidirectional introgression. At an introgression node, a lineage traces back along one of the two parental branches with probabilities $\phi$ and $1-\phi$. The latent history of each locus records the genealogy, its coalescence times and those parental paths. Their BPP implementation conditions on a specified network topology and averages over these histories when estimating divergence and introgression times, population sizes and inheritance probabilities from multilocus alignments. This realizes the lineage-introgression interpretation of horizontal transmission within a coalescent model. [Flouri et al. (2020), Fig. 1B and D, Eq. (1), pp. 1212–1213](https://doi.org/10.1093/molbev/msz296).

Page and Charleston posed the question. The cited authors developed the methods. Codex checked the match to the question and prepared this record.
