# Source and novelty audit

## Source question

- Scotland and Steel (2015), *Circumstances in Which Parsimony but not
  Compatibility will be Provably Misleading*, Systematic Biology 64:492–504,
  [DOI](https://doi.org/10.1093/sysbio/syv008),
  [open full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC4395848/),
  [author manuscript](https://arxiv.org/abs/1409.3274).
- Theorem 1(iii) bounds an expectation. The Discussion, p. 498, explicitly warns
  that the competing-tree events are dependent and requests a proof that the
  generating tree itself is unlikely to remain globally MP.
- The source's criterion involves `m²(L−1)²/(Mn)` and its proof allows only a
  relatively small signal. This draft gives a different regime: `m=n−3`, fixed
  `M=3`, on an explicit infinite class of shapes.

## Earlier work that must not be claimed as new

- Fischer, Galla, Herbst and Steel (2014), *The most parsimonious tree for random
  data*, [DOI](https://doi.org/10.1016/j.ympev.2014.07.010),
  [arXiv](https://arxiv.org/abs/1406.0217). Pairwise preference bias vanishes with
  the number of random characters; same-shape labelings have equal MP
  probabilities. Finite-sample shape bias is proved; persistence of asymptotic
  shape bias is suggested by simulation. The paper also discusses unique
  MP in the long-alignment limit. A pure-noise orbit argument is therefore not
  counted here as a new result.
- Wenzel and Siddall (1999), *Noise*, Cladistics 15:51–64,
  [DOI](https://doi.org/10.1111/j.1096-0031.1999.tb00394.x), studies appended random
  characters and the number of synapomorphies per node experimentally.
- Fitch (1971), [DOI](https://doi.org/10.2307/2412116), supplies the classical
  recurrence and its minimum-change interpretation.
- Semple and Steel (2003), *Phylogenetics*, supplies the standard binary-tree
  edge counts and split-system interpretation.

## New claim proposed for review

The finite root-message invariance makes **disjoint** balanced quartets an
independent family of local score obstructions. The exact three-column count
then implies exponential failure of global MP despite complete internal-split
signal and contamination fraction tending to zero. The constructive repair has
an exact integer score gain. The source and the targeted subsequent/related
literature search did not reveal this fixed-three-column theorem. This is not
an exhaustive priority search or independent expert novelty review.

## Stopped routes / remaining questions

- A general relabeling-orbit bound with finite-sample anti-concentration was
  considered. Its pure-noise portion follows from earlier work, and a complete
  new tree/probability Lean bridge was not pursued after the stronger local
  result became available.
- Arbitrary original tree shapes, especially unexpanded caterpillars, remain
  outside the local construction.
- The source's precise expectation-theorem regime and the stronger claim that
  all inferred splits disagree with the original signal remain open here.
- General noise-column counts have an exact multinomial DP in `checks/verify.py`;
  only the three-column theorem is in the submitted Lean targets.
- Maximum-compatibility guarantees are cited as source background, not asserted
  as newly proved here.
