# Source and novelty audit

Audited 29 November 2026. This is a bounded literature check, not an exhaustive novelty certification.

## Exact source model

Criscuolo, Berry, Douzery, and Gascuel, *SDM: A Fast Distance-Based Approach for (Super)Tree Building in Phylogenomics*, Systematic Biology 55(5), 740–755 (2006), [DOI](https://doi.org/10.1080/10635150600969872). The author-hosted [manuscript](https://www.lirmm.fr/~vberry/Publis/SDM-draftWithFluo.pdf) was read in its model section and appendix.

- The deformation is **one scale per gene and one offset per taxon within each gene**, not a scalar offset per matrix.
- Equations (4), (5), and (6) normalize scales globally, offsets per taxon, and offsets per gene. One gene constraint is redundant.
- The appendix derives a correct nullspace criterion, then proposes a global equation count as a generic diagnostic, explicitly allowing exceptional rank dependencies. Our result characterizes a structural exception; it does not pretend that the authors proved a universal count criterion.
- The paper's proportional model is `Δ_g = θ_g D`; the present full-kernel theorem uses this same model. The additional arbitrary-input invariance theorem does not require it.
- The paper's constraints allow signed offsets. Our rates are positive. In the explicit tree construction sufficiently small translations keep all deformed pendant lengths positive, preserving each input topology.

## Other catalogue questions and prior work

`sdm.1` has a direct follow-up: Criscuolo and Gascuel, [*Fast NJ-like algorithms to deal with incomplete distance matrices*](https://doi.org/10.1186/1471-2105-9-166), BMC Bioinformatics 9:166 (2008), [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC2335114/). It introduces NJ*, BIONJ*, and MVR* with cubic running time. We therefore did not relabel incomplete-distance NJ as a new result.

The primary 2014 paper [*Combining Distance Matrices on Identical Taxon Sets for Multi-Gene Analysis with Singular Value Decomposition*](https://pmc.ncbi.nlm.nih.gov/articles/PMC3986248/) discusses SDM, its zero-offset variant SDM*, other weighting work by Criscuolo and Michel, and the MinCV approach of Abeysunderra, Field, and Gu. These are reasons not to claim that alternative weighting itself is new. That paper treats identical taxon sets and did not supply the sparse incidence kernel characterized here.

Additional search queries included the full SDM title with `unique`, `constraints`, `overlap`, and `identifiability`; `Criscuolo additive constants uniqueness`; and `super distance matrix rank deficiency`. Results about species distribution models or other meanings of SDM were discarded. The 2010 assessment *Accuracy of phylogeny reconstruction methods combining overlapping gene data sets* and the 2011 *Polynomial Supertree Methods Revisited* describe SDM but did not reveal this characterization in the accessible text. The 2016 ERaBLE paper was identified as related calibration work; full-text access was inconsistent, so we do not claim an exhaustive audit of it.

## Claimed contribution and limits

The contribution is the entire normalized kernel for an infinite hub-and-spokes panel family, its persistence for arbitrary noisy inputs, genuine positive binary-tree examples with a complete but nonadditive output, and irredundant linear anchors with an exact calibration algorithm. The global sparse-data problem and statistical constraint selection remain open. The result is a **partial answer to `sdm.3`**, with an obstruction relevant to `sdm.2`.

The Lean files are manually source-reviewed proof drafts. No compilation or formal-kernel verification was performed. Exact Python graph/rank checks are separate evidence and are not substituted for kernel checking.
