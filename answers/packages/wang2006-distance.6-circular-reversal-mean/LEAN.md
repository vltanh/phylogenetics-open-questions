# Lean draft

[Model.lean](lean/CircularReversalMean/Model.lean) represents circular signed genomes by fixing an anchor gene and using a linear signed word for the remaining genes. The same two-cut choice gives a single legal circular inversion, including single-gene intervals. Gaps are unordered pairs of extremities. The hit set records every original gap cut at a step, whether or not the history restores it.

| Lean declaration | Manuscript claim |
| --- | --- |
| boundedHitSet | Lemma 2, degree bound for positive deficits |
| exactDeficit | Theorem 3, binomial-basis numerator |
| coefficientInversion | Theorem 3, equation (2) |
| deficitLaw | Theorem 3, positive deficit probabilities |
| topCoefficient | Corollary 4, bounds on the leading constant |
| earlyCoefficients | The two-, three-, and four-step table |
| sparseBound | Theorem 5, finite sparse-regime bounds |

Seven library proofs remain unfinished. The Challenge has the same declarations and the Solution points to the library. The coefficient complexity and the asymptotic corollaries remain in the paper. Lean and Comparator compilation were deferred. The standalone package contains the exact toolchain and dependency pins.
