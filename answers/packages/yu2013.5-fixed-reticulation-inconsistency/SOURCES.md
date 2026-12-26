# Sources, selection and attempted routes

Audit date: 29 November 2026. Base repository commit: `0960bcc`.

## Selection and nonduplication

The catalogue contains 101 theoretical rows in “Reconstruction and reconciliation from multiple input trees.” Main and PRs through #104 were screened before assignment. A fresh exact-ID PR search for `yu2013.5` returned no earlier PR. Li's minimal shared-cluster problem (`li2014.3`, PRs #51/#52), Wawerka's removed-node question (`wawerka2021.2` / `wawerka2022.2`, PR #43), and the already covered TreeNet existence problem (`hellmuth2019.1`) were excluded.

Priority went to old, concrete algorithmic/complexity questions and a broad consistency obstruction. Parallel work targeted the 2009 cophylogeny question, this 2013 criterion question, the 2019 RF consensus question and the 2021 displayed-tree complexity question. This directory concerns only `yu2013.5`.

## Primary sources and relationship

1. Yu, Barnett and Nakhleh (2013), *Parsimonious Inference of Hybridization in the Presence of Incomplete Lineage Sorting*. DOI [10.1093/sysbio/syt037](https://doi.org/10.1093/sysbio/syt037); [open full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC3739885/). Read the methods on coalescent histories, network branches, MUL-trees, fixed-reticulation searches, and discussion of Scenario III. The authors explicitly report data sets where a wrong network has fewer extra lineages than the truth. Our novelty claim is the exact normal level-1 certificate, explicit uniform parameter region and finite-sample bound, not first noticing failure empirically.
2. Than and Rosenberg (2011), *Consistency properties of species tree inference by minimizing deep coalescences*. DOI [10.1089/cmb.2010.0102](https://doi.org/10.1089/cmb.2010.0102); [author manuscript](https://rosenberglab.stanford.edu/papers/ThanRosenberg2011-JCB.pdf). Rooted species-tree inconsistency is prior work. Both candidates here have one genuine reticulation and the correct count is known.
3. LeMay, Libeskind-Hadas and Wu (2022), *A polynomial-time algorithm for minimizing the deep coalescence cost for level-1 species networks*. DOI [10.1109/TCBB.2021.3105922](https://doi.org/10.1109/TCBB.2021.3105922). The catalogue records the existential question at §4, p. 2652. Both counterexample networks satisfy the article’s level-1 restriction. The same authors’ earlier WABI paper gives the matching vertex-map and path-map definition and the sum of extra lineages over the original arcs. The exact 2022 journal text was unavailable during this review, so the correspondence is inferred from its catalogue entry, abstract and the same authors’ earlier definition. [2022 article abstract](https://pubmed.ncbi.nlm.nih.gov/34406946/), [LeMay, Wu and Libeskind-Hadas 2021, §2.1](https://doi.org/10.4230/LIPIcs.WABI.2021.1)
4. Wawerka et al. (2022), *Embedding gene trees into phylogenetic networks by conflict resolution algorithms*. DOI [10.1186/s13015-022-00218-8](https://doi.org/10.1186/s13015-022-00218-8). Their optimal-displayed-tree objective is distinct from the network-branch objective studied here; these definitions were separated during the audit.
5. Zhu, Yu and Nakhleh (2016), *In the light of deep coalescence: revisiting trees within networks*. DOI [10.1186/s12859-016-1269-1](https://doi.org/10.1186/s12859-016-1269-1). Parental/weakly displayed tree distributions and anomaly phenomena are prior work. Our sampled hybrid leaf has one lineage, so the true generating distribution is exactly a two-caterpillar mixture without an independent-lineage approximation.

Searches for later analytic network-MDC inconsistency proofs did not locate this certificate. Negative search results do not establish exhaustive novelty.

## Parked route: reticulation-visible RF consensus

Question `markin2019.1` asks whether RF-embedding Pareto results extend beyond tree-child networks. The agent checked the original distinction between weak Pareto, all-optimum/all-embedding properties, and reticulation ordering. A proposed obstruction sought a reticulation-visible network whose displayed common-cluster profile needs more reticulations after separation. Targeted enumeration and finite LP exploration found no witness. This supplies no positive theorem. The tree-child proof uses private tree-path leaves unavailable at every vertex in general reticulation-visible networks. The extension remains unresolved, and no solution PR is claimed for it. The agent then independently audited the concrete histories and coalescent law in this package.

## Strengthening decisions

The initial rational witness was extended to the full polynomial comparison, every inheritance probability, the entire `x,y ≥ 3/4` region, the exact finite-sample tilted-moment bound and cancellation of arbitrary count-based penalties. The comparison is sufficient for inconsistency; further global optimizer enumeration would not strengthen that conclusion and was not pursued. Arbitrary-taxon embeddings and a consistent replacement criterion are not asserted.

### Final literature refresh

A final search for network MDC inconsistency also located the 2017 simulation
study, *Simulation-Based Evaluation of Hybridization Network Reconstruction
Methods in the Presence of Incomplete Lineage Sorting*,
<https://doi.org/10.1177/1176934317691935>. It reports increasing MP-PhyloNet
error with additional loci as evidence suggesting inconsistency. This reinforces
the distinction already made in the manuscript: the claimed contribution is the
explicit fixed-reticulation mathematical certificate, uniform parameter region,
and finite-sample bound, not the first observation that network parsimony can
fail. The search did not locate an earlier proof of these particular claims;
that search is not an exhaustive guarantee of novelty.
