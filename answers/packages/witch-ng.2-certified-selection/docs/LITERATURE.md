# Literature on profile selection

[WITCH-NG, Section 7](https://doi.org/10.1093/bioadv/vbad024) proposes scoring fewer HMMs for each query. The implementation uses the following rules.

- [`score_calc.rs`](https://github.com/RuneBlaze/WITCH-NG/blob/301643d86d5eca66d294ac8a2dc2dd119fa3ef42/src/score_calc.rs) computes the reciprocal of a sum of relative masses. In exact arithmetic the unnormalized mass is `n_h * 2^b_h`, with a common denominator over reported hits, followed by selection of up to ten models by descending mass with smaller identifiers preferred in ties. The selected list need not be sorted.
- [`adder.rs`](https://github.com/RuneBlaze/WITCH-NG/blob/301643d86d5eca66d294ac8a2dc2dd119fa3ef42/src/adder.rs) gives a supported alignment pair the selected model's normalized weight times the nongap count of the corresponding subset column.
- [`external.rs`](https://github.com/RuneBlaze/WITCH-NG/blob/301643d86d5eca66d294ac8a2dc2dd119fa3ef42/src/external.rs) calls `hmmsearch --max --noali -E 999999999`. Parsing uses the final sequence bit score.

[UPP2](https://doi.org/10.1093/bioinformatics/btad007) descends through the higher-scoring child and retains the best encountered model. EarlyStop can terminate when both children fall below the incumbent. UPP2 can break ties at random. In the replicated family the first branch comparison is strict.

[SPIRAL](https://doi.org/10.1145/1401890.1401924) and the [extended paper](https://www.tkl.iis.u-tokyo.ac.jp/new/uploads/publication_file/file/342/Fujiwara_TKDD200909.pdf) use optimistic estimates and refinement for exact best-state-path model identification, including top-k queries. The certificate here bounds the sum over paths. [BanditUPP](https://doi.org/10.1093/bioinformatics/btae225) accelerates selection using a k-mer proxy.

**Sean R. Eddy (2011), Accelerated Profile HMM Searches.** [DOI](https://doi.org/10.1371/journal.pcbi.1002195), [open text](https://pmc.ncbi.nlm.nih.gov/articles/PMC3197634/).

The [official HMMER guide](https://eddylab.org/software/hmmer/CURRENT/Userguide.pdf) and [`src/p7_pipeline.c`](https://github.com/EddyRivasLab/hmmer/blob/9acd8b6758a0ca5d21db6d167e0277484341929b/src/p7_pipeline.c) show that the final sequence bit score is not simply an uncorrected Forward log-likelihood. The pipeline applies composition-related correction and can replace a whole-sequence score with a domain-reconstruction score. The pipeline source is pinned to revision `9acd8b6758a0ca5d21db6d167e0277484341929b`. An upper bound on raw Forward mass is therefore insufficient without a separate domination argument for the final reported score.

The word index ranks each subset by its maximum row intersection with the query. An optional threshold on the best intersection triggers exhaustive scoring. The [experiment](../implementation/README.md) compares these rules against the pinned implementation. The `-Z` option keeps the original chunk size for sequence E-values. The final alignment metric measures only pairs involving a query.
