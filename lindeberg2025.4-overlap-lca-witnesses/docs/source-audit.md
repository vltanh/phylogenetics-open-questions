# Primary-source audit

Audit date: 29 November 2026. This records the sources actually inspected, not a
claim that all relevant literature has been exhausted.

| Primary source | Relevant prior result or scope | Treatment in this draft |
| --- | --- | --- |
| A. Lindeberg and M. Hellmuth, *Simplifying and Characterizing DAGs and Phylogenetic Networks via Least Common Ancestor Constraints*, BMB 87 (2025), 44. [DOI](https://doi.org/10.1007/s11538-025-01419-z), [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC11821803/) | Lemma 3.3 gives upward closure of witness sizes; the N3O condition excludes three pairwise overlapping clusters; Section 7 gives NP-completeness for the general decision problems. The conclusions ask for the all-inner-vertices fixed-size characterization and minimum size. | Upward closure is explicitly credited and re-proved for a self-contained development. The new bound generalizes the N3O mechanism. No new general hardness claim is made. |
| M. Hellmuth and A. Lindeberg, *Characterizing and transforming DAGs within the I-lca framework*, DAM 378 (2026), 584–593. [DOI](https://doi.org/10.1016/j.dam.2025.08.037), [author version v2](https://arxiv.org/html/2411.14057v2) | Develops I-lca constraints and structural/regularity characterizations; discusses pairwise overlap in related cluster-system definitions. | Inspected for the current status and possible overlap. No arbitrary overlap-clique witness bound or local-mask optimization theorem was found in this source. Its other characterization results are not claimed here. |
| M. Hellmuth, A. Lindeberg and V. Moulton, *Regularizing and Normalizing DAGs and Phylogenetic Networks*, BMB 88 (2026), 209. [DOI](https://doi.org/10.1007/s11538-026-01783-4), [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC13687143/) | Develops regularizing/normalizing operations and cluster-based network structure. | Inspected as a later paper identified in the catalogue. No overlap-clique witness bound was found. The draft does not repackage its regularization theory as new. |

The strongest proposed new statement is the private-obstruction clique theorem
and its sharp bound for **every** inclusion-minimal LCA or unique-LCA witness.
The obstruction-mask recurrence is a standard finite-cover dynamic programming
method specialized through an exact source-model reduction; the contribution
claimed for the algorithm is this precise application, preprocessing, and full
witness specification, not invention of set-cover dynamic programming.

The interval spectrum is prior work. The common-size criterion follows from
intersecting these intervals. The source-model Lean bridge, sharp Hasse family,
and independent exact solver make the partial answer concrete. General
optimization, sharper structural classifications, and parameterized complexity
in overlap number remain open within the scope of this draft.
