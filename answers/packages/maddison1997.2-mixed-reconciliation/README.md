# Mixed-event reconciliation and species-tree inference

## Original question

Maddison’s Table 1 uses the same gene trees to illustrate why changing the assumed discordance process can change the most-parsimonious species tree. The closing discussion of those examples asks for one fit that can invoke deep coalescence, duplication and horizontal transfer. It raises the search over reconciliation scenarios and the relative weight of the different events. [Maddison (1997), “Which Process(es) to Invoke?”, pp. 530–531](https://best.phylolab.net/papers/1997Maddison.pdf#page=9).

## Exact comparison of mixed reconciliation scenarios

Chan, Ranwez and Scornavacca define a reconciliation of a rooted binary gene tree into a supplied dated binary species tree using dated clades. A state can carry a subset of the descendant species of a population, allowing alternative inherited alleles to persist within that population before they sort among its descendants. The event rules include duplications, transfers between contemporaneous species branches, losses and sorting. Algorithm 2 uses a designated set of internal species branches on which lineage sorting can occur. The authors use a maximum branch length to choose them and allow other ways to designate the set. An earlier model by Stolzer et al. instead represents the regions admitting lineage sorting by species polytomies and checks the time consistency of candidate optima afterward. [Chan et al. (2017), Definition 3 and Section 4](https://hal.science/hal-02154862/document), [Stolzer et al. (2012), Sections 2.1–2.2](https://doi.org/10.1093/bioinformatics/bts386).

A duplication, transfer or loss incurs its own supplied cost. For an incomplete lineage sorting event the cost is its supplied weight times the number of full branches in the original species tree on which both resulting lineages would persist, evaluated before further events. Figure 3 shows how a subsequent loss contributes its own cost. Theorem 5 proves optimality for the fixed inputs, and backtracking recovers the reconciliation. Section 5 gives $O(|G||S|^2)$ time when the number of branches in any connected region designated for lineage sorting is bounded. [Chan et al. (2017), Definition 4, Fig. 3, Algorithm 2, Theorem 5 and Section 5](https://doi.org/10.1016/j.jtbi.2017.08.008).

Given a finite pool of already dated and annotated candidate species trees, one can sum these exact costs over the input gene trees for each candidate at the same weights and select the minimum within that pool. The theorem covers each score. Selecting topology and dates when the candidate pool is unspecified, and deciding how much an extra lineage should cost relative to a duplication or transfer, require further inference.

## Species-tree search and mixed-process simulation

SpeciesRax starts with inferred gene family trees and searches for a rooted species tree by optimizing topology, root placement and duplication, transfer and loss intensities. Its UndatedDTL likelihood contains those events and has no model for genealogical lineages failing to coalesce within an ancestral population. [Morel et al. (2022), “The UndatedDTL Model” and “Maximum Likelihood Rooted Species Tree Search”](https://doi.org/10.1093/molbev/msab365).

SimPhy supplies a generative model in which locus-level duplication, loss and horizontal transfer run within a species tree, and gene trees evolve within the resulting locus trees by coalescence. Thus all three processes can generate discordance under one model. The simulation runs forward from supplied trees or simulated trees and rates. Fitting the mixed process to observed gene trees and optimizing the species topology are separate inference tasks. [Mallo, de Oliveira Martins and Posada (2016), “The Simulation Model” and Fig. 1](https://doi.org/10.1093/sysbio/syv082).

Maddison posed the question. The cited authors developed the models and algorithms. Codex checked their scope and prepared this record.
