# Source audit and target selection

Audit date: 29 November 2026. This is a focused literature screen, not an exhaustive novelty claim.

## Selected: allman2022.2

Primary source: Allman, Baños and Rhodes, *Identifiability of species network topologies from genomic sequences using the logDet distance*, Journal of Mathematical Biology 84 (2022), 35, [DOI](https://doi.org/10.1007/s00285-022-01734-2), [open author manuscript](https://pmc.ncbi.nlm.nih.gov/articles/PMC9192096/).

Relevant source locations:

- Sections 2.3–2.4: finitely many GTR classes, stationary distributions, and lineage-independent time-varying rate scalars.
- Proposition 4: equality of the two sister–outgroup logDet distances for a `3₂`-cycle.
- Proposition 9: every normalized sister coordinate in `(0, 1/2)` is attained.
- Figure 13: the extent beyond `1/2` is unknown. The catalogue's informal wording about detectability is broader than this remaining question; the source already demonstrates some detectability.

The proposed mechanism is replication of the sister sampling experiment. It gives a precise finite-law target whose conclusion rules out the dashed extension. The Lean development establishes the complete finite-law implication. It does not encode the NMSC process or prove its restriction and mutation consistency; the original question is therefore recorded as partial progress.

Related later sources checked:

- Rhodes, Baños, Xu and Ané (2025), *Identifying circular orders for blobs in phylogenetic networks*, [DOI](https://doi.org/10.1016/j.aam.2024.102804). The source concerns circular-order identifiability for outer-labeled planar blobs, rather than the missing normalized-triple boundary.
- Currie et al. (2026), *Semialgebraic Conditions for Identifying Triangles in Phylogenetic Networks*, [arXiv:2606.26673](https://arxiv.org/abs/2606.26673). Its stated model uses Jukes–Cantor substitution without coalescence; its model descriptions do not settle the NMSC/GTR-mixture boundary treated here.

Searches for later primary work on the logDet dashed-extension question did not locate a resolution. The paper makes no claim that this proves novelty.

## Older target screened: nanuq.5

The 2019 NANUQ paper requested an additional statistical test for a model comprising three line segments meeting at the star point. Primary source: [DOI](https://doi.org/10.1186/s13015-019-0159-2).

Later primary work already substantially addresses that direction: Allman, Baños, Mitchell and Rhodes (2024), *TINNiK: inference of the tree of blobs of a species network under the coalescent model*, [DOI](https://doi.org/10.1186/s13015-024-00266-2), especially Appendix C.2, Propositions 5–6. It derives the singular three-line cut-model likelihood-ratio distribution and supports the implemented cut test. Repackaging a generic exact or intersection-union test would not be a sufficiently new contribution, so this candidate was deferred.

## Older targets screened: cai2020.1 and cai2020.2

Primary source: Cai and Ané, *Assessing the fit of the multi-species network coalescent to multi-locus data*, Bioinformatics 37 (2021), 634–641, [DOI](https://doi.org/10.1093/bioinformatics/btaa863).

Section 4.2 conjectures that the star phylogeny minimizes the asymptotic variance of the aggregate outlier-count statistic. This is a thresholded joint-quartet statistic, not simply the variance of quartet concordance factors. Its dependence on joint tail events makes a direct variance comparison substantially harder than a covariance calculation. The discussion asks for general-network dependence calculations to avoid simulation.

An analytic recursion on joint quartet restrictions could advance the second question, but a generic covariance-sum identity alone would not answer the authors' algorithmic goal. No sufficiently strong theorem was established during this screen. These problems remain deferred; no result about them is claimed in this directory.
