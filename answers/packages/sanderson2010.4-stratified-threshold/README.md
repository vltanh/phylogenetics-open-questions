# Universal decisiveness under stratified taxon sampling

The [paper](docs/paper.pdf) gives the sharp leading coefficient of the logarithmic locus threshold for universal decisiveness. The sampling model uses finitely many taxon classes with fixed Bernoulli probabilities and positive population exponents. Every taxon and locus incidence is independent. Tree observations are exact induced restrictions, corresponding to $q=1$. The threshold holds after any fixed number of locus erasures.

The coefficient comes from minimizing the maximum projected divergence per population exponent. The projections account for the overlap of taxon triples. With a rarely sampled sublinear class, the expected number of missing triples can diverge even when the probability of any missing triple tends to zero.

## Reproduction

Run `python checks/check.py` and `python checks/verify.py` from this directory. The checkers enumerate coverage matrices, verify overlap and projected-mass bounds with rational probabilities, and test the homogeneous formula and rare-class example. `grid_threshold(classes, denominator)` in [threshold.py](checks/threshold.py) estimates the coefficient on a simplex grid using floating-point arithmetic.

Build the manuscript with `tectonic -X compile docs/paper.tex`. From `lean/`, run `lake build` and `lake env lean scripts/Audit.lean`. The registered Lean results cover finite cuts and erasures, shared-row histogram invariance, the overlap identity, and the finite minimum-of-projections bound under event and mass hypotheses. The paper gives the specialization to the stratified experiment, the asymptotic threshold and the examples. [Comparator](lean/palomar/Strata/comparator.json) · [Archive checksum](submission.sha256)
