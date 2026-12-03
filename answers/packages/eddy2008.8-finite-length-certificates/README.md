# Certified finite-length score tails for short profile HMMs

This draft addresses `eddy2008.8`, Eddy's finite-length question in the Discussion on p. 12. It gives an exact Viterbi endpoint and tail and endpoint certificates for both scores. All finite calculations retain the boundary probabilities and placements. The tail bracket has a prescribed horizontal score tolerance. The polynomial running-time guarantee holds at fixed state dimension. The draft also gives an exact low-information example and fixed-core unihit limits.

[Manuscript PDF](docs/paper.pdf) · [TeX](docs/paper.tex) · [Original question](https://doi.org/10.1371/journal.pcbi.1000069)

Run `python checks/verify.py` for independent rational enumeration and the executable prefix and rounding routines. The checks exercise 1,996 exact tail queries, 1,185 low-information comparisons and 18,837 insert-repeat scores.

[Draft Lean declarations](lean/FiniteProfile/Main.lean) · [Standalone Palomar source archive](submission/palomar-submission.tar.gz)

There are eight unfinished Lean proofs. Lean compilation and Comparator were deferred. The toolchain and dependencies are pinned. OpenAI Codex wrote the paper and Lean draft, directed by The-Anh Vu-Le. Sean R. Eddy formulated the question and developed the alignment model.
