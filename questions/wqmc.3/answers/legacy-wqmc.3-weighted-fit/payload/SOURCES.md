# Sources and novelty review

Research date: 29 November 2026. No historical priority claim is made from a search alone.

## Original question and precise attribution boundary

The repository row `wqmc.3` identifies Avni, Cohen, and Snir, *Weighted Quartets Phylogenetics*, Systematic Biology 64(2), 233–242 (2015), DOI [10.1093/sysbio/syu087](https://doi.org/10.1093/sysbio/syu087), “Summary and Conclusion, p. 241.” It asks for a deeper understanding of weighted quartet fit.

The [primary bibliographic/abstract record](https://pubmed.ncbi.nlm.nih.gov/25414175/) and [publisher abstract](https://academic.oup.com/sysbio/article-abstract/64/2/233/1630954) confirm the authors' weighted-tree comparison objective. The subscription full text was not obtained. The [author Dryad deposit](https://datadryad.org/dataset/doi:10.5061/dryad.r9k57) lists the wQMC test package; archive download attempts failed.

A [publicly indexed PDF](https://pdfs.semanticscholar.org/1071/47f03d3d498b65d41cf31f322611b984573e.pdf) is **Ashu Gupta's presentation**, not the original paper. Slide 14 gives `(d_h−d_l)/(exp(d_h−d_m)*d_h)`. For an additive quartet, the four-point sums are `P,P+2I,P+2I`, so this reduces algebraically to `2I/(P+2I)`. This secondary source suggested the metric specialization; it is not used as primary authority for original-paper attribution. The draft explicitly defines the weighting and records the remaining attribution check.

## Primary score implementation

[Yunheng Han and Erin Molloy, TREE-QMC study `wQfit.py`](https://github.com/molloy-lab/tree-qmc-study/blob/9beae6f195c5cf0226364b22b477e3649f432899/han2023improving/tools/wQfit.py), immutable commit `9beae6f195c5cf0226364b22b477e3649f432899`, contains the primary study implementation. Its code computes the numerator coefficient 2 for matching resolutions and −1 for different resolutions, and normalizes by the two sums of squared weights. It explicitly attributes the score to Avni et al.

This implementation first derives weights from one shared empirical quartet-count table. It therefore verifies the **score formula**, not this draft's independent metric weights for two input trees. That distinction is retained in the manuscript and metadata. The related [TREE-QMC supplementary material](https://genome.cshlp.org/content/suppl/2023/08/08/gr.277629.122.DC1/Supplemental_Materials.pdf) uses weighted fit in its evaluation framework.

## Closest metric reconstruction literature

- Grünewald, Huber, Moulton, and Semple, *Encoding phylogenetic trees in terms of weighted quartets*, Journal of Mathematical Biology 56 (2008), 465–477, DOI [10.1007/s00285-007-0125-3](https://doi.org/10.1007/s00285-007-0125-3). The [primary author manuscript](https://ir.canterbury.ac.nz/server/api/core/bitstreams/245e91ce-9ca3-4a6d-b476-a6f9f0106ec0/content), Section 1 and Theorem 1, treats unnormalized internal quartet lengths and determines a tree up to its pendant lengths. The observation map differs from `2I/(P+2I)`, which includes pendant information and removes common scale.
- Yourdkhani and Rhodes, *Inferring Metric Trees from Weighted Quartets via an Intertaxon Distance*, Bulletin of Mathematical Biology 82 (2020), 97, DOI [10.1007/s11538-020-00773-4](https://doi.org/10.1007/s11538-020-00773-4), [primary full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC7654726/). This also reconstructs using unnormalized quartet internal lengths. The present six-fibre and seven-caterpillar results concern a different map.
- The generic perfect-fit identity is elementary normalized inner-product/Dice-type algebra. It is not presented as the new contribution. The proposed new contribution is the finite metric rigidity/ambiguity boundary and its explicit positive fibre.

## Searches and assessment

Queries included exact `wQfit`, weighted quartet fit metric/injectivity, normalized quartet branch-length identifiability, and the original title/DOI. Both search engines and the primary TREE-QMC code were checked. No exact match to the displayed family or the universal positive balanced-six/seven-caterpillar rigidity statements was found.

The question was unworked in the repository at selection. Literature searches cannot prove novelty or absence of prior unpublished work. Before a journal submission, obtain the original Avni full text or author source, confirm the intended normalization, and have a domain expert review the novelty and mathematical statements. No author was contacted and no author endorsement is implied.
