# Research scope and checkpoint

Question `probcons.2` (2005): avoid a quadratic number of initial all-pairs posterior
matrices in probabilistic consistency. No prior exact-row PR was found in the
round-2 repository audit.

## Primary-source screen

- Do, Mahabhashyam, Brudno and Batzoglou (2005), DOI10.1101/gr.2821705,
  https://ai.stanford.edu/~chuongdo/papers/probcons.pdf . Stage3 and Methods p337:
  `(1/n) sum_z P_xz P_zy`, with `P_xx = I`. Match posteriors are marginals of
  finite monotone pairwise alignments; unmatched residues account for row/column
  deficits. The method deliberately drops intermediate gap terms and is a
  heuristic transformation, not an exact multiple-alignment posterior.
- ProbCons1.12 original source, mirrored at
  https://sources.debian.org/src/probcons/1.12-16/Main.cc . `DoRelaxation` doubles
  current Pxy for the two endpoint anchors, adds other products, divides by n.
  The caller replaces the posterior array each round: identity blocks are reset
  on every iteration. The implementation then masks positions absent from the
  current sparse support and thresholds the new matrix. The present low-rank
  algorithm targets the unmasked normalized transform; it does not reproduce
  these support restrictions or thresholded binary output exactly.
- Gudyś and Deorowicz (2017), QuickProbs2, DOI10.1038/srep41553,
  https://pmc.ncbi.nlm.nih.gov/articles/PMC5282490/ . Methods stageI still computes
  all sequence-pair posterior matrices. Selective consistency reduces subsequent
  relaxations, not that initial quadratic number.
- Bradley et al. (2009), Fast Statistical Alignment,
  https://doi.org/10.1371/journal.pcbi.1000392 . Section 'Selection of a subset of
  pairs for alignment speedup' already uses a spanning tree and random additional
  pairs. This is credited prior work. It feeds sequence annealing rather than
  approximating the complete normalized ProbCons consistency transform with an
  all-entry and repeated-round error guarantee.
- Paten et al. (2009), Sequence progressive alignment,
  https://doi.org/10.1093/bioinformatics/btn630 . A related strategy for processing
  long genomic sequences and recycling memory, requiring careful distinction.
- Hoeffding (1963), DOI10.1080/01621459.1963.10500830: concentration is classical
  background, not the proposed new mathematical contribution.

## Established draft claims

1. Match-marginal double substochasticity, preserved by identity-reset consistency.
2. A length-independent factor2 max-entry stability bound for one round.
3. Shared uniform anchor sampling, all-entry concentration, repeated-round error,
   MEA/SP regret and tie-safe optimal-set screening.
4. Exact block-diagonal-plus-low-rank recurrence through all further fixed rounds.
   Factor width is sum of sampled sequence lengths, not the number of samples.
   The core can become indefinite; positivity comes from the represented transform.
5. Explicit limitations for exact/deterministic reconstruction in the general
   posterior-matrix oracle model, not a lower bound for one fixed biological HMM.

A supplied guide tree and aggregated column features allow profile scoring without
materializing all pairwise matrices. This does not claim globally optimal MSA or
identical guide-tree construction. Full dense output remains quadratic in residues.
Novelty of this synthesis is subject to specialist review; sampled comparisons,
randomized matrix multiplication and Hoeffding bounds are established methods.

## Completion checkpoint

The six-result paper and the complete Lean source proof drafts are present.
Exact rational verification recorded 8,988 passed assertions; the default
prototype uses 9 pair-HMM calls rather than all 15 pairs, with no additional
posterior calls after anchor preparation. These are finite implementation checks,
not a Lean compilation or empirical biological benchmark.

The detailed primary-source and predecessor screen is in `docs/LITERATURE.md`.
In particular, Drineas–Kannan–Mahoney (2006), DOI10.1137/S0097539704442684,
is credited for classical randomized matrix multiplication. The proposed
contribution is the source-specific combination and exact repeated-round closure.
