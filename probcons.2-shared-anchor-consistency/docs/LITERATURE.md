# Source, scope and novelty audit

## Catalogue and repository freshness

`questions.tsv`, row `probcons.2`, records Do et al. (2005), Results/PREFAB,
printed page 334: find a formulation of probabilistic consistency that avoids a
quadratic collection of initial all-pairs posterior matrices. The catalogue
classifies it as theoretical heuristic alignment.

The coordinating agent's round-2 audit contained 213 PR records. Searching their
titles and bodies for the exact row and `probcons` found no previous question
package at selection time. The audit snapshot SHA-256 was
`fb8e5b0dc60283e6a56e3fc94220ec9b63a2c65e6e27b07aea89f583e15ec705`.
This is a repository-history screen, not proof of worldwide bibliographic priority.

## Primary sources actually consulted

| Source | What was checked | Consequence for this result |
|---|---|---|
| Do, Mahabhashyam, Brudno and Batzoglou, *ProbCons*, Genome Research 15 (2005), 330–340, [doi:10.1101/gr.2821705](https://doi.org/10.1101/gr.2821705); [author PDF](https://ai.stanford.edu/~chuongdo/papers/probcons.pdf) | Original question, algorithm step 3, posterior derivation, normalization, gaps, expected-accuracy progressive scoring | The target is the average of intermediate match-marginal products. Gaps create row/column deficits; they are not renormalized away. Consistency is a heuristic, not an exact joint posterior. |
| Original ProbCons 1.12, [Main.cc](https://sources.debian.org/src/probcons/1.12-16/Main.cc/) | `DoRelaxation`, its caller and source comments: double the current pair matrix, add all other intermediates, divide by sequence count, mask old support, rebuild sparse matrix | Self blocks are effectively identity at every round. Current support masks and repeated numerical thresholding are excluded from the low-rank theorem. |
| Bradley et al., *Fast Statistical Alignment*, PLoS Computational Biology 5 (2009), e1000392, [doi:10.1371/journal.pcbi.1000392](https://doi.org/10.1371/journal.pcbi.1000392) | Full primary text, especially “Selection of a subset of pairs for alignment speedup” | Spanning-tree plus random selected sequence comparisons are prior work. FSA changes the sequence-annealing input; it is not a uniform-entry approximation theorem for the full normalized ProbCons transform. |
| Gudyś and Deorowicz, *QuickProbs 2*, Scientific Reports 7 (2017), 41553, [doi:10.1038/srep41553](https://doi.org/10.1038/srep41553); [full primary text](https://pmc.ncbi.nlm.nih.gov/articles/PMC5282490/) | Methods stage I and selective consistency | Its stated initial stage computes all sequence-pair posterior matrices. Selecting intermediate sequences lowers later consistency work. The present question concerns the initial posterior-query count. |
| Paten, Herrero, Fitzgerald, Beal and Birney, *Sequence progressive alignment, a framework for practical large-scale probabilistic consistency alignment*, Bioinformatics 25 (2009), 295–301, [doi:10.1093/bioinformatics/btn630](https://doi.org/10.1093/bioinformatics/btn630) | Primary methods on alignment bands, cut-points and streamed forward/backward calculations | Its “anchors” are aligned residue segments used for constrained, memory-efficient genomic alignment. Those differ from shared random intermediate **sequences**. This package does not claim priority for anchor-based alignment or memory recycling. |
| Kim and Ma, *PSAR-Align: improving multiple sequence alignment using probabilistic sampling*, Bioinformatics 30 (2014), 1010–1012; online 12 Nov 2013, [doi:10.1093/bioinformatics/btt636](https://doi.org/10.1093/bioinformatics/btt636) | Full primary methods and complexity paragraph | It samples suboptimal alignments, estimates pair frequencies, and feeds FSA. It reports quadratic-in-sequence-count work for its pair-posterior stage. Sampling alignments is established; it differs from sampling outer block products of fixed source marginals. |
| Drineas, Kannan and Mahoney, *Fast Monte Carlo Algorithms for Matrices I: Approximating Matrix Multiplication*, SIAM Journal on Computing 36 (2006), 132–157, [doi:10.1137/S0097539704442684](https://doi.org/10.1137/S0097539704442684) | Primary bibliographic record and matrix-product sampling framework | Randomized matrix multiplication and sampled outer products are established ingredients. No new generic sampling principle is claimed. |
| Hoeffding, *Probability inequalities for sums of bounded random variables*, JASA 58 (1963), 13–30, [doi:10.1080/01621459.1963.10500830](https://doi.org/10.1080/01621459.1963.10500830) | Classical bounded-sum concentration; Mathlib's corresponding bounded sub-Gaussian theorem | The exponential concentration inequality is prior mathematics. The Lean draft derives the instance from independence and bounded observables, rather than assuming a concentration conclusion. |

The locally inspected author PDF SHA-256 was
`e2a9fb43245c4bbb41abe03101c388360972b1c9b4ebb5f721bbaa168c72f884`.
The locally inspected original `Main.cc` SHA-256 was
`4e3273cafa8dfd72de06a9005da86c6dbc62b234cebb5e4277eee4ca915a0328`.
The original source was retrieved from the Debian `1.12-11` data URL; the later
`1.12-16` source page exposes the same original code structure. Third-party source
files and article PDFs are not redistributed in the submission.

## Claim being proposed

The proposed contribution is an alignment-specific combination: shared sequence
anchors save initial posterior queries; actual match-marginal block constraints
produce a sequence-length-independent stability bound; an exact block-diagonal
plus low-rank recurrence preserves every later unmasked identity-reset round;
and aggregated profile scores inherit entrywise, regret and tie-screening bounds.
Explicit oracle completions explain why exact reconstruction or a prescribed
small anchor set cannot have the same unrestricted worst-case guarantee.

This is a partial answer for the paper's unmasked mathematical transformation.
It does not solve support-mask preservation, the original all-pairs guide tree,
biological accuracy validation, total-runtime improvement in every parameter
regime, or optimal global MSA. The oracle lower bound permits arbitrary finite
matching posteriors for each pair; it does not assert simultaneous realization
by one fixed biological pair-HMM. The prototype's symmetric A/B pair-HMM is a
fully specified demonstration model, not the original amino-acid parameters.

## Search coverage and limits

Primary-source searches included combinations of “probabilistic consistency”,
“sampling”, “anchor”, “posterior matrices”, “quadratic”, “selected pairs”,
“randomized matrix multiplication” and “block approximate matrix multiplication”.
FSA, QuickProbs 2, Pecan and PSAR-Align were screened specifically to avoid
presenting already used sparse comparisons as a new general idea. The targeted
search found no matching theorem package for the exact recurrence plus the
stated guarantees. That finding does not establish exhaustive novelty; review
by specialists in randomized linear algebra and sequence alignment is required.
