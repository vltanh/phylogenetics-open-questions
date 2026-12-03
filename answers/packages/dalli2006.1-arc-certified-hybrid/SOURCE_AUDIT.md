# Sources for dalli2006.1

- Dalli, Wilm, Mainz and Steger, Bioinformatics 22(13), pp. 1593–1599.
  In §3.1 Eq. (1) the three marginal probabilities supply a structural
  and sequence combination. Section 3.3 uses it for progressive profile
  scoring, and §4.1.1 describes the variant with unweighted sequence
  substitutions in paired regions. Section 5, p. 1597 proposes using
  rigorous full-matrix pair alignments within the multiple-alignment
  procedure. The distinct next sentence proposes refinement, which is
  the subject of dalli2006.2. [StrAl paper](https://doi.org/10.1093/bioinformatics/btl142)
- Hofacker, Bernhart and Stadler, Bioinformatics 20(14), pp. 2222–2227.
  Equations (2)–(3) give the full-matrix pair objective and recurrence.
  Equation (4) combines full probability matrices and Eq. (5) gives
  a coarse, structure-only vector match. The authors' PMmulti release
  v1.1 implements two independent flags. In pmmulti.pl lines 71–87
  --slow_pairwise runs the full procedure and fills the similarity
  matrix from the scores. Lines 93–115 run fast or full profile
  merges according to --fast_progressive. The fast merge does not
  read the initial exact match and arc tracebacks. Equations (1) and
  (5) of the two papers give different vector scores. The script
  available at the author host as pmmulti and pmmulti.pl has SHA-256
  3368ee8849b39e95e6e4569f4a0b1426cbdadcdbfa2f9caaf2373e71893fb80e.
  [PMcomp paper](https://doi.org/10.1093/bioinformatics/bth229), [PMmulti script](https://www.tbi.univie.ac.at/RNA/PMcomp/pmmulti.pl)
- Siebert and Backofen's MARNA generates sequence–structure pair
  alignments and assembles them with T-Coffee. Wilm, Higgins and
  Notredame's R-Coffee uses a pairwise library and base pairing
  information in the R-score, including structural pair-aligner input.
  These are precedents for retaining structural pair information in
  a fast assembly. They use different profile scores and do not
  certify the intact-arc objective considered here.
  [MARNA](https://doi.org/10.1093/bioinformatics/bti550), [R-Coffee](https://doi.org/10.1093/nar/gkn174)
- Kruspe and Stadler, Methods, give a three-probability match score
  in progressive triplet alignment. Will et al.'s LocARNA retains
  explicit arcs and uses sparse structural alignment at the profile
  stage. The draft instead uses StrAl's vector score and a separate
  bonus on simultaneous retention of two cells of a full pair traceback.
  [Triplet alignment](https://doi.org/10.1186/1471-2105-8-254), [LocARNA](https://doi.org/10.1371/journal.pcbi.0030065)

All-state PR searches for dalli2006.1, Dalli, StrAl and PMcomp were checked.
No prior answer combined the given vector merge score with a certified
intact-arc traceback bonus. Other structural alignment methods above supply
related mechanisms. The biological examples in those sources were not used.
