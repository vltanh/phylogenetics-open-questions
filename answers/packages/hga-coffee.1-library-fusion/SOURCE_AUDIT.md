# Source question and related methods

- HGA-COFFEE Eq. (1) uses weighted agreement with a library divided by
  the weighted pair-projection length. Figure 4 and Eq. (2) give a
  SegmentDP recurrence whose diagonal gain counts intergroup residue
  pairs present in the library. Section 3.3 selects a window of length
  2 through 60, with one or two rows in one group. Section 3.5 constructs
  the fixed library using pairwise Needleman–Wunsch. The conclusion asks
  for local and global pairwise evidence in the library and the
  corresponding change to SegmentDP. [Liu, Huo and Wang (2005)](https://doi.org/10.1007/11527503_56)
- COFFEE's Eqs. (1) and (2) define the normalized score and the agreement
  count. Pair weights use the percentage identities of the fixed
  pairwise library alignments. The window optimizer allows any declared
  nonnegative pair weights and scores each retained pair projection
  column with its original weight. [Notredame, Holm and Higgins (1998), p. 410](https://doi.org/10.1093/bioinformatics/14.5.407)
- The T-Coffee primary library pools weighted ClustalW global and
  Lalign local matching evidence. The extension incorporates support
  through third sequences, and the progressive method scores profile
  merges using the extended library. M-Coffee allows aligner-dependent
  weights and tests duplicate alignments. This package normalizes each
  source channel and solves a window problem with a shared
  projection-length denominator. [Notredame, Higgins and Heringa (2000), Fig. 1 and pp. 206–209](https://doi.org/10.1006/jmbi.2000.4042), [Wallace et al. (2006), Methods and Discussion](https://doi.org/10.1093/nar/gkl091)
- ProbCons combines pair-HMM match posteriors using probabilistic
  consistency. PSI-Coffee and TM-Coffee construct evidence from
  homolog profiles, with the server paper considering external
  databases at several redundancy levels. The supplied channel
  distributions in this package describe matches of the input
  pair. [Do et al. (2005)](https://doi.org/10.1101/gr.2821705), [Chang et al. (2012)](https://doi.org/10.1186/1471-2105-13-S4-S1), [Floden et al. (2016)](https://doi.org/10.1093/nar/gkw300)
- Dinkelbach gives the auxiliary subtractive objective for a fractional
  program. For a fixed pair of window profiles, the auxiliary problem
  is an additive grid DP. A finite rational separation bound controls
  how many such oracle calls the optimizer needs. [Dinkelbach (1967)](https://doi.org/10.1287/mnsc.13.7.492)
- The [sparse SegmentDP package](https://github.com/vltanh/phylogenetics-open-questions/pull/1446)
  concerns the original additive recurrence. Related catalogue work
  treats published T-Coffee libraries, additive graph-profile fusion,
  and bounded-width alignment with contact agreement. [T-Coffee libraries](https://github.com/vltanh/phylogenetics-open-questions/pull/1008), [graph-profile fusion](https://github.com/vltanh/phylogenetics-open-questions/pull/1277), [contact agreement](https://github.com/vltanh/phylogenetics-open-questions/pull/1450)
