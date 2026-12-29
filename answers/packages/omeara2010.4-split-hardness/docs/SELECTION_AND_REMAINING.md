# Next-question screening, 2026-11-29

This is a screening ledger, not a claimed result or a new question package.

## Repository audit

The fresh audit covered all 400 pull requests returned by the GitHub all-state search, 427 local remote/PR refs, and 15,791 unique historical text blobs. All 43 theoretical rows in the requested family were considered. A literal-ID search does not by itself establish absence of conceptual overlap; known equivalent questions and parked routes were also inspected.

New explicit exclusion: `qr-star.7`, and its equivalent `quintet-rooting.10`, were already considered and parked in `brejova2017.4-scaled-rooting/RESEARCH.md`, blob `5281b4b46debac95d6a90806eb4c5649fdaecc1e`. The ledger says the classify-all-quintets/extract-triples/BUILD route and adaptive ordinal-query reconstruction were not packaged because the assembly ideas already exist and no additional substantive result was found.

Other O'Meara directions are conservatively deprioritized: the existing split-hardness research ledger records nonbinary reconciliation and statistical delimitation routes as explored and parked, although it does not list each question ID separately.

## Ranked possible next investigations

### 1. allman2017.2: probabilistic split-score separation

No noncatalogue literal-ID hit or dedicated PR was found. The original question asks for quantitative true/false split-score separation and support decisions.

Primary follow-up: Long and Kubatko, *Hypothesis Testing With Rank Conditions in Phylogenetics* (2021), DOI <https://doi.org/10.3389/fgene.2021.664357>, full text <https://www.frontiersin.org/journals/genetics/articles/10.3389/fgene.2021.664357/full>. It provides rank-based single-quartet tests. Its introduction explicitly does not claim simultaneous application to the three SVD scores. Section 3.2 uses approximations for some moment bounds; section 3.3.4 also provides a nonasymptotic Bretagnolle–Huber–Carol bound. Therefore it would be inaccurate to characterize all its results as merely asymptotic.

A possible extension is a common empirical-distribution error certificate controlling all split flattenings simultaneously, since reshaping preserves the Frobenius norm and distance to a rank-constrained set is Lipschitz. This yields simultaneous gap control without a separate union bound over flattenings. At this stage that is only a routine concentration observation, not an established novel phylogenetic result; no package is warranted without a stronger characterization or practical algorithm.

Related primary literature on `allman2017.3`: Stevenson et al., *Evaluation of the Relative Performance of the Subflattenings Method for Phylogenetic Inference* (2023), DOI <https://doi.org/10.1007/s11538-023-01120-z>, <https://link.springer.com/article/10.1007/s11538-023-01120-z>. It develops software and compares score distributions, split-balance effects, and long-branch effects. It does not establish a universal balance correction. A new result must be distinguished from that existing program.

### 2. gatesy2019.2: common source of MP-EST biases

No noncatalogue literal-ID hit or dedicated PR was found. Primary original: Gatesy et al., *Partitioned coalescence support reveals biases in species-tree methods and detects gene trees that determine phylogenomic conflicts* (2019), DOI <https://doi.org/10.1016/j.ympev.2019.106539>, <https://pubmed.ncbi.nlm.nih.gov/31226465/>. The author's publication page links its manuscript: <https://www.markpsimmons.com/publications>.

A later overlapping route is Gatesy et al., *Iterative deletion of gene trees detects extreme biases in distance-based phylogenomic coalescent analyses* (2022), bioRxiv <https://doi.org/10.1101/2022.03.08.483551>. Its existence, exact title, authors, and preprint-only status are confirmed by the primary author publication list <https://sites.google.com/site/danielbsloan/publications>. The full preprint could not be retrieved through the web tool during this screening; therefore a full-literature-resolution claim is not made here. Indexed abstract excerpts suggest extensive overlap with outlier weighting and interrelated biases. A new theorem would need a general treatment of MP-EST's optimized shared branch parameters, not simply a rephrasing of gene leverage or examples.

### 3. arenas2014.1: sign of codon-model misspecification bias

No noncatalogue literal-ID hit or dedicated PR was found. Primary original: Arenas and Posada, *Simulation of Genome-Wide Evolution under Heterogeneous Substitution Models and Complex Multispecies Coalescent Histories* (2014), DOI <https://doi.org/10.1093/molbev/msu078>, <https://pmc.ncbi.nlm.nih.gov/articles/PMC3995339/>. The discussion explicitly asks why ignored region-varying among-site rate variation biases M5/M8 upward while M0 remains accurate in the reported scenario, and why changing codon frequencies induces the opposite effect.

This is a substantive older question, but a believable solution requires analysis of the actual codon-model likelihood/KL projection and nuisance branch parameters. A generic mixture counterexample or a one-parameter surrogate would not answer the authors' intended question. No theorem was established in this screening.

## Decision

No new question package is started. The substantive extensions—Brownie denominator-sensitive split hardness and generic consistent inference from exact block symmetry tests—were prioritized for independent source review. The first is now proved in this package for the exact-neutral triplet model with represented-locus normalization. The candidates above remain research leads; they are neither claimed solved nor asserted wholly open after an exhaustive literature search.
