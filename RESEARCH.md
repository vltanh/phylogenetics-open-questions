# Research record

Status: **Claimed** draft algorithmic answer to `kolbow2026.1`.
Screened November 29, 2026; this record is a bounded literature/repository screen, not an exhaustive priority claim.

## Selection

Older quartet/network questions were screened first. QNet's 2007 weighting direction (`qnet.1`) already has expected-internal-length, site-pattern, geometric and squangle-based approaches; no new substantial weighting theorem was established here. The supernetwork extension (`qnet.2`) is already represented by SuperQ. The selection effect on D (`durand2011.1`) has direct later work, including a 2025/2026 paper on population-size differences under purifying selection. These directions were not repackaged as new solutions.

Prior repository and conversation work excluded Yang's split threshold, QS-Net septet evaluation, NANUQ dependence/error/minimality questions, SNaQ hybrid-placement work and several blob-tree reconstruction questions. The PR screen through #251 found no package for `kolbow2026.1`.

The newer Kolbow question has a precise practical bottleneck and a stronger structural opportunity: share every continuation state across all quartet queries. This led to the selected direction.

## Primary sources and distinction

1. Kolbow, Justison, Solís-Lemus, *Beyond Level-1: Fast Inference of Generic Semi-directed Phylogenetic Networks* (2026), Section 2.2, DOI https://doi.org/10.64898/2026.04.17.719296. The original source describes copying/reducing the network for each quartet and asks about in-place computation. The preprint full text was read through its author-posted ResearchGate record when the direct bioRxiv page returned 403.
2. Yu, Degnan, Nakhleh (2012), https://doi.org/10.1371/journal.pgen.1002660. General network gene-tree probabilities through MUL-tree conversion; this is not a new ability claimed here.
3. Yu, Ristic, Nakhleh (2013), https://doi.org/10.1186/1471-2105-14-S15-S6. Weighted ancestral configurations, including reticulation-choice bookkeeping to preserve dependence when descendant calculations are combined.
4. Ané, Fogg, Allman, Baños, Rhodes (2024), https://doi.org/10.1007/s00285-024-02050-7. Quartet-specific recursive network reduction and exchangeable correlated inheritance. The present local coefficients and first-merger idea are credited to this established framework.
5. Allman, Baños, Garrote-López, Rhodes (2024), https://doi.org/10.1007/s11538-024-01339-4. Explicit first-coalescence and three/four-lineage exchangeability arguments used in identifiability.
6. Cummings, Curiel, Currie, Kagy, Ranasinghe, Rhodes (2026), https://arxiv.org/abs/2608.03544, Section 3.2, Algorithm 1 and Remark 3.5. The supplied paper text was read directly. It first deletes edges outside a supplied gene tree's taxon set, recursively modifies the network and gene tree, and obtains all m-tet CFs by enumerating gene trees/subsets. It does not state the shared fixed-graph four-location table or its all-quartet V⁴ bound.

Search terms included “quartet concordance factors polynomial algorithm”, “first coalescence network algorithm”, “ancestral configurations networks”, “QNet quartet weights Fourier”, and the exact Kolbow title/DOI. SymbolicQuartetCF.jl was also checked as a known symbolic adaptation of the existing quartet algorithm.

## Established result

- A concrete vertex-location recurrence with at most four continuations per state.
- First-processed-merger absorption, justified even when the processing order differs from chronological order.
- Sharing across all initial quartet states: at most V⁴ labelled states.
- Arbitrary network level and parent-arc multiplicities, with independent or exchangeable correlated inheritance local to each reticulation.
- Complete rational reference implementation and independent full-genealogy checks.

## Remaining work

- Kernel-check the Lean draft and execute Comparator/NanoDa.
- Formalize the continuous-time NMSC interpretation and Python refinement, which are explicit current boundaries.
- Integrate a floating-point/vectorized version into SNaQ.jl and measure realistic time/memory against its current evaluation strategy.
- Decide whether sparse reachable-state scheduling or a memory-reduced table is best for very small quartet subsamples.
- Conduct further specialist priority review. No outside authors were contacted.

No result is asserted for reticulation mechanisms coupled by an additional latent variable across distinct hybrid vertices.
