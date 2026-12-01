# Question selection and literature audit

Audit date: **2026-11-29** (user-facing America/Chicago date).

## Exact catalogue item

`boyce2015.2`, Alignment → Alignment quality, theoretical, 2015:

> When do duplicate (tied) distance measures actually lead to alignment instability, given that this depends on whether they are the lowest values in the distance matrix at a clustering step?

Source: Boyce, Sievers and Higgins, *Instability in Progressive Multiple Sequence Alignment Algorithms*, Results and discussion p. 7, DOI [10.1186/s13015-015-0057-1](https://doi.org/10.1186/s13015-015-0057-1).

The paper's subsequent algorithm-symmetry subsection also discusses order-dependent distance calculations. That is a separate source of instability and not modeled by a fixed symmetric matrix.

## Repository exclusions

Base repository `vltanh/phylogenetics-open-questions`, main commit `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

- Read catalogue, current directory names, `drafts.tsv`, and all fetched remote history for `boyce` paths/messages.
- Inspected the root's snapshot of 286 PR titles/bodies across open and closed PRs and searched the connector for `boyce2015` and guide/tie terms. No prior `boyce2015.2` work was found.
- Related PR [75](https://github.com/vltanh/phylogenetics-open-questions/pull/75), `corpet1988.1`, addresses strict no-tie cycles in alignment–clustering iteration. Its convergence counterexamples do not investigate tie-induced guide nonuniqueness; this question is distinct.
- Existing Alignment quality work on weighted maxZ (`ahola2006.2`, PR110), Noisy circular ordering (`dress2008.4`, PR106), and MISFITS rooting (`misfits.1`, PR122) was excluded from selection.

This is a point-in-time search, not a guarantee against later concurrent work or unpublished material.

## Primary literature checked

| Source | Relevant established result | Consequence for this draft |
|---|---|---|
| Boyce et al. 2015, [paper](https://pmc.ncbi.nlm.nih.gov/articles/PMC4599319/) / [publisher PDF](https://almob.biomedcentral.com/counter/pdf/10.1186/s13015-015-0057-1) | Sequence-order instability; repeated distances may be irrelevant if they are not selected minima; separate asymmetric-distance effects. | Fix a symmetric matrix and a specified guide algorithm, and retain Partial status for the full alignment question. |
| Gronau and Moran 2006, [primary manuscript](https://staff.fmi.uvt.ro/~daniela.zaharie/bioinfo2016/proiecte/biblio/PhyloTrees/UPGMA_efficientImplem.pdf), Lemma 3.2 and Theorem 3.3 | Literal UPGMA weighted mean; disjoint merges commute; locally closest executions can be reordered to globally closest ones. | The swapping principle and faster UPGMA implementation are known. We prove the required strict residual and exact one-run criterion from that machinery, not claim to invent average-link confluence. |
| Fernández and Gómez 2008, [DOI](https://doi.org/10.1007/s00357-008-9004-x), *Solving non-uniqueness in agglomerative hierarchical clustering using multidendrograms* | Variable-group clustering handles tied groups with a multidendrogram. | Tie-aware alternatives are established. Our target is whether the original binary algorithm has one clade output; we do not replace it with a variable-group algorithm. |
| Leal, Llanos, Restrepo, Suárez and Patarroyo 2016, [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC4727313/), DOI 10.1186/s13321-016-0114-x | Cluster frequencies over the set of alternative dendrograms; definitions of tie/no-tie extremes and enumeration between them. | Do not claim first all-tie analysis. Our diagnostic needs no enumeration to decide uniqueness. |
| Segura-Alabart, Serratosa, Gómez and Fernández 2022, [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC9487649/), DOI 10.1093/bib/bbac312 | Nonunique UPGMA from original or emergent ties; previously proposed ways to handle them. | Emergent ties as a phenomenon are known. The displayed strict-metric witness is a small exact certificate, not a discovery that averaging can create ties. |

Additional targeted searches: `UPGMA ties unique dendrogram`, `UPGMA unique disjoint`, `UPGMA ties matching`, `UPGMA unique strict nearest`, `hierarchical clustering uniqueness ties reciprocal`, and `ties in proximity unique criterion`.

The search did **not** establish that the general original question is solved in literature. It did establish that the main swapping mechanism, detection of ties, alternative dendrograms and multidendrogram methods are existing work. No historical-priority claim is made for the exact diagnostic. A specialist novelty review remains appropriate before journal submission.

## What was established

An exact iff criterion on one selected complete UPGMA run, actual finite-set/arithmetic-mean formal definitions, a complete witness after failure, an exact rational implementation and a strict-metric emergent-tie example. There is no bound on the number of leaves, blocks or distance values.

A finite profile computation additionally separates stable from unstable final alignments on two distinct length-five triples with the same unigram matrix, under a specified uniform linear-gap score and unique profile optima.

## What remains open in the original direction

A practical exact characterization of final-MSA equality for general profiles and scoring models; the input permutations realized by a named implementation's tie rule; NJ and other guide methods; asymmetric or approximate distance code; and biological justification for choosing one alignment among equal-distance alternatives. These are substantive residual questions, not settled by guide uniqueness.
