# Lean draft

The model uses the two-bit state group, a shared independent rate at each site, and independent transition kernels down the branches conditional on that rate. The finite success probability sums the site-pattern law over alignments. It counts a strict winning split and valid corrections. The ties and the rare use of an undefined-distance completion have no effect on the limiting comparison in the manuscript.

| Lean target | Manuscript claim |
| --- | --- |
| quartetLikelihood | Theorem 1, the bivariate normal limit and error bound |
| shortPendants | Theorem 2, both small-pendant coefficients |
| benchmarkScale | Corollary 3, the certified four-model ordering |
| deepGamma | Theorem 4, continuous-gamma growth |
| deepJC | Theorem 4, homogeneous JC growth |
| deepReversal | Theorem 4, the eventual probability reversal |

Six library proofs remain unfinished. The statements for unequal pendants and for matched finite categories are presented in the manuscript. Challenge and Solution state the same target signatures, and the latter references the library proofs. The toolchain, Mathlib and transitive dependencies are pinned. Lean and Comparator compilation were deferred.
