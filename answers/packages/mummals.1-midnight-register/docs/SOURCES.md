# Source and prior work

- Pei and Grishin (2006), p. 4367, Table 2 p. 4369, Table 4
  p. 4372, and Discussion p. 4373. Q-score is the fraction
  of reference residue pairs recovered. Its denominator is
  the number of aligned reference pairs. In Table 2
  MUMMALS HMM_3_3_1 has mean Q 0.329 and 0.520 on the
  0–10% and 10–15% SCOP bins. Table 4 gives differences
  of at least 0.1 in Q or TM-score on comparisons among
  aligners for 1,207 pairs below 20% identity. The source
  says that only about half or fewer of the pairs are
  correctly aligned on average for divergent inputs.
  It suggests both meta-alignment and more evolutionary
  or structural information. The 50% is an empirical
  description and Table 2 already has a value of 0.520.
  [MUMMALS](https://doi.org/10.1093/nar/gkl514)
- Pei and Grishin (2007), §2.1, §3.1 and Table 1
  pp. 804–805. Second numbers of slash-separated SCOP
  cells are multiple-alignment tests. These show
  0.457 versus 0.329 at 0–10% and 0.619 versus 0.520
  at 10–15%, for PROMALS versus MUMMALS. First numbers
  use pairwise tests. The PROMALS input includes profiles
  from PSI-BLAST and predicted secondary structure.
  [PROMALS](https://doi.org/10.1093/bioinformatics/btm017)
- Pei, Kim and Grishin (2008), pp. 2297–2299,
  Table 1, Figure 2. Table 1 PROMALS3D (D + S)
  scores 0.602 and 0.805 on the SABmark Twilight
  Zone and Superfamilies sets with DaliLite and
  sequence information, versus PROMALS at 0.393
  and 0.665. The prose gives 0.603 for the first
  number. With structure fed to only half of the
  inputs the scores are 0.475 and 0.716. The positive
  control supplying the pairwise references achieved
  about 0.71 and 0.87. The authors note transitivity
  conflicts in those references, so the control is
  an achieved score and may differ from the optimum
  over global MSAs. SABmark selects fold and superfamily
  groups using criteria distinct from the SCOP bins.
  [PROMALS3D](https://doi.org/10.1093/nar/gkn072)
  [SABmark](https://doi.org/10.1093/bioinformatics/bth493)
- Rajapaksa et al. (2022), §§3–4, Figures 2–3
  and Table 1. A million SCOPe family/superfamily
  pairs are compared using expected distance from
  posterior sequence alignment to three structure
  alignments. Expected substitution and inferred
  Markov time differ from pair identity measured
  on a reference. Their analysis yields empirical
  inference zones under that metric.
  [Sequence alignment inference limits](https://doi.org/10.1093/bioinformatics/btac247)
- Pantolini et al. (2024), §§3.1, 3.4, Fig. 3B
  and Supp. Table S4. The 1,032 HOMSTRAD pairs
  comprise the first and last member of each
  family. Metrics are sensitivity and precision
  against curated structural alignments. A separate
  structure-similarity estimation test uses the
  under-30% identity data. The HOMSTRAD results are
  averaged across their selected family pairs. Spicer et
  al. (2025) also compare pairwise predictions
  on HOMSTRAD, including embedding-based and
  structural alignment methods.
  [Embedding-based alignment](https://doi.org/10.1093/bioinformatics/btad786)
  [Later HOMSTRAD comparison](https://doi.org/10.1038/s41598-025-23319-x)
- Hoeffding (1963), Theorem 2, bounds identity tail
  probabilities for independent columns. ProbCons
  uses maximum expected accuracy in reward
  calculations for possible residue pairs. The
  draft's new steps are the disjoint high-coverage
  register family, its Q minimax statement, and
  the finite-time bound using its column
  likelihood second moment.
  [Concentration](https://doi.org/10.1080/01621459.1963.10500830)
  [ProbCons](https://doi.org/10.1101/gr.2821705)

Repository and all-state GitHub searches covered the
exact ID, MUMMALS, PROMALS3D, midnight zone and SABmark
identity. PR #1494 answers the separate homolog-based
secondary-structure question `mummals.2`. PR #1496
answers `mummals.3` on incorporating evolutionary
and structural evidence. The existing `barton1987.3`
published answer cites PROMALS. This package records
benchmark gains and a statistical bound for
`mummals.1` without changing other question records.
[PR #1494](https://github.com/vltanh/phylogenetics-open-questions/pull/1494)
[PR #1496](https://github.com/vltanh/phylogenetics-open-questions/pull/1496)
