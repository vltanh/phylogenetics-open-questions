# Exact banded Gibbs draws for Mitchison's tree-HMM

[Paper PDF](docs/paper.pdf) · [TeX](docs/paper.tex) · [Standalone Palomar source](submission/mitchison1999.1-palomar.zip)

Mitchison asks for faster Bayesian sampling of alignments in his match/delete tree-HMM. This draft replaces a full leaf Gibbs calculation by an exact banded draw whenever a first-exit bound proves that the uniform class draw lies inside the band. The fallback uses the full prefix graph and tracks paths that ever leave the band, including those that later return. Every update has the same law as the original leaf Gibbs draw. Existing internal realignment and tree moves can be retained, so the full sampler's transition kernel stays the same. [Mitchison, Eq. (6), pp. 16–17 and 21](https://doi.org/10.1007/PL00006524)

The proof gives a short-branch family with positive probability for every feasible path. For a profile of even length M, a word of length M/2 and local mismatch probabilities at most 1/(8M²), expected leaf-update arithmetic is O(M) after profile construction. Tabulating the full feasible grid for the same input costs Θ(M²). The resulting savings concern one update. Quantifying gains on the original globins remains empirical.

The Python reference uses rational nonnegative profile weights and unbiased uniform-bit comparisons. It accepts band layer sets, falls back to a flagged full table when needed, and includes a close-leaf fixture. Python 3.10 or newer runs the independent check.

    python checks/verify.py

The checker compares 11,475 path probabilities across 1,143 exact scenarios, exercises 468 actual fallback draws, and checks the cost certificate on seven close-leaf sizes.

The Lean draft has fifteen statements and fifteen unfinished proofs. It states the star-rule factorization, restricted and flagged recurrences, the first-exit bound, exact traceback and output law, and the quantitative close-leaf result. Lean and Comparator compilation were deferred. The [Lean project](lean/) pins the toolchain and all dependency revisions.

Research direction by The-Anh Vu-Le. OpenAI Codex developed the certificate and proofs, implemented the sampler and checks, and drafted the Lean and Palomar statements. Mitchison and the cited authors receive credit for their models and prior algorithms.
