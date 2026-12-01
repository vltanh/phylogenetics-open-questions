# Selection, provenance and remaining work

## Selection decision

The chosen catalogue item is **burleigh2006.3**, from the 2006 paper *Supertree Bootstrapping Methods for Assessing Phylogenetic Variation among Genes in Genome-Scale Data Sets*, discussion p. 439, DOI [10.1080/10635150500541722](https://doi.org/10.1080/10635150500541722). The authors propose adapting missing-data bootstrap methods by imputing missing cells or modelling the taxon-concealment process. This package addresses the identifiability prerequisite of that programme.

The parent research task screened 126 repository PRs on 29 November 2026 and reported no existing question overlap for this item. This directory is one question, and no catalogue status is changed by this package. The problem remains broader than our result.

## Stopped route: ordinary two-tier resampling (`burleigh2006.2`)

A plain proposal to resample genes and then sites would rediscover existing work. Seo, Kishino and Thorne (2005), [DOI 10.1073/pnas.0408313102](https://doi.org/10.1073/pnas.0408313102), explicitly study this two-stage procedure. Their [primary text](https://pmc.ncbi.nlm.nih.gov/articles/PMC555482/) and [PubMed record](https://pubmed.ncbi.nlm.nih.gov/15764703/) establish the overlap. Simmons et al. (2019), [DOI 10.1016/j.ympev.2018.10.001](https://doi.org/10.1016/j.ympev.2018.10.001), further compare resampling schemes in coalescent analyses.

Moore, Smith and Donoghue (2006), [DOI 10.1080/10635150600920693](https://doi.org/10.1080/10635150600920693), use a hierarchical supertree procedure that samples within each locus's bootstrap profile. Inspection of their [author-hosted primary PDF](https://donoghuelab.yale.edu/sites/default/files/159_moore_systbiol06.pdf) distinguishes this stratified procedure from an outer resampling of genes. We do not mark the catalogue item solved merely because their word “hierarchical” appears.

## Novelty boundary for the chosen route

1. **Parity cancellation is prior art.** Sullivant (2012), [arXiv:1107.2880](https://arxiv.org/html/1107.2880v1), [DOI 10.1137/110843459](https://doi.org/10.1137/110843459), presents Humphries' rooted-triple parity construction in a lower bound for phylogenetic mixture disentangling. Our paper credits it.
2. **The specific event matters.** Independent replacement of separate rooted triples can hide the mixture while leaving the individual clade marginals unchanged. The two-comb construction instead has the exact clade event `S=C or S∩C=∅`, so its highest parity contrast is nonzero for every chosen clade size from 2 through n−1.
3. **Missing-data consistency under MSC is not contradicted.** Nute, Chou, Molloy and Warnow (2018), [primary text](https://pmc.ncbi.nlm.nih.gov/articles/PMC5998899/), [DOI 10.1186/s12864-018-4619-8](https://doi.org/10.1186/s12864-018-4619-8), prove consistency under suitable subset coverage for restricted coalescent-based models. Our witness laws are unrestricted mixtures and need not lie in the MSC family.
4. **A common tree is different from a distribution of trees.** Decisiveness criteria for a single full tree do not by themselves identify a full-mixture clade probability.
5. Searches of missing-data supertree support, hierarchical bootstrapping, mixture disentangling, clade probability identification and complete subset distributions did not locate this exact all-clade complete-occupancy criterion. This is a provisional novelty assessment, not an exhaustive priority certification.

The Burleigh p. 439 discussion was retrieved through indexed full-paper text; the DOI and [PubMed record](https://pubmed.ncbi.nlm.nih.gov/16861207/) identify the primary source. A retrieval mirror was [Paperzz](https://paperzz.com/doc/9214437/supertree-bootstrapping-methods-for-assessing-phylogenetic); citations in the paper point to the original publication, not the mirror.

## What is established

- Actual binary-tree witness for every n≥3 and prescribed nontrivial rooted clade.
- Full restricted-tree distribution equality for every proper mask, including empty/singleton observations.
- Sharp universal identification criterion for known independent concealment and arbitrary finite real-weight full-tree laws.
- Exact witness gap (2^{1-n}), without claiming maximality.
- A common-mixture witness with clade probabilities (1/2\pm2^{-n-1}).
- Finite separation bounds for the explicitly defined completion-then-majority bootstrap.

## Remaining work, prioritized

1. Complete Lean elaboration, kernel and axiom checks, then run the independent Palomar comparator. This task explicitly excluded compilation.
2. Ask an independent phylogenetics specialist to assess novelty against mixture reconstruction and supertree support literature; verify the paper's scope and attribution before external publication.
3. Determine the largest possible clade-probability gap under equality of every proper restriction. The current witness can be small for large n.
4. Characterize restricted families, especially MSC mixtures and biologically specified locus heterogeneity, where incomplete coverage can identify the target.
5. Derive finite-sample procedures and uncertainty intervals for positive but rare full occupancy, or principled partial-identification intervals when occupancy is absent.
6. Extend or refute analogous statements for unrooted split support. The present rooted-comb proof does not establish an arbitrary unrooted-split theorem.
7. Model dependent concealment or repeated linked restrictions of the same locus explicitly; those are different observed experiments.

No result about generic inverse-probability weighting, generic missingness bias, or ordinary hierarchical bootstrap is claimed as a new contribution.
