# Lean scope

[Reconstruction](lean/TkfWordOverlap/Reconstruction.lean) proves that each row's length, counts of words whose final letter differs from the anchor, and de Bruijn divergence determine its overlapping word counts. The proof counts all complete windows, restricts the difference to edges that append the anchor, and uses the collapse of this shift to the all-anchor context. It applies also when the word length is one or a row is shorter than the word length.

[Probability](lean/TkfWordOverlap/Probability.lean) proves normalization, the tail formula and the ordinary and rate-gap-scaled means of the geometric root law. It also proves the last convergence step of the rare-event transfer given an eventual one-sided comparison with arbitrarily small slack.

The manuscript covers the independent ancestral-family construction, bounded moments and full support, the multinomial bounds and lattice translations, and the regenerative Gaussian and boundary limits. The continuous-time kernel definitions specify the model. Their realization, the quantitative comparison bound, the TKF91 contiguity theorems and the total variation limits are manuscript results.

The [Challenge](lean/palomar/TkfWordOverlap/Challenge.lean) and [Solution](lean/palomar/TkfWordOverlap/Solution.lean) expose the formal scope through the [Comparator specification](lean/palomar/TkfWordOverlap/comparator.json). The [axiom audit](lean/scripts/Audit.lean) covers the Solution exports.
