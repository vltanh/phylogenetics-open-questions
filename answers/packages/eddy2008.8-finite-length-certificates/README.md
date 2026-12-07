# Certified finite-length score tails for short profile HMMs

This draft addresses `eddy2008.8`, Eddy's finite-length question in the Discussion on p. 12. It gives an exact Viterbi endpoint and tail and endpoint certificates for both scores. All finite calculations retain the boundary probabilities and placements. The tail bracket has a prescribed horizontal score tolerance. The polynomial running-time guarantee holds at fixed state dimension. The draft also gives an exact low-information example and fixed-core unihit limits.

[Manuscript PDF](docs/paper.pdf) · [TeX](docs/paper.tex) · [Original question](https://doi.org/10.1371/journal.pcbi.1000069)

Run `python3 checks/verify.py` for independent rational enumeration alongside the executable prefix and rounding routines. The checks cover tail and endpoint brackets, short low-information profiles, finite insert repetitions and input boundaries.

[Lean proofs](lean/FiniteProfile/Main.lean) · [Comparator](lean/palomar/FiniteProfile/comparator.json) · [Standalone Palomar source archive](submission/palomar-submission.tar.gz)

From `lean/`, run `lake build` and `lake env lean scripts/Audit.lean`. Lean verifies the Viterbi endpoint, suffix bounds, rounded distortion and tail bounds, exact mass updates, low-information inequalities, the two-match example, the loop removal inequality and the flank-factor limit. The manuscript proves the bit complexity, almost-sure score limits and endpoint saturation probability.

Sean R. Eddy posed the question and developed the alignment model. Lee A. Newberg developed the importance sampling estimate of finite-length score tails. The-Anh Vu-Le directed the research.
