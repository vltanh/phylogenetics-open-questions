# The zero set of reconstruction complexity for binary symmetric channels

This package addresses [mezard2005.5](../../../questions/mezard2005.5.json). Marc Mézard and Andrea Montanari asked what the zeros of the actual asymptotic complexity mean for tree reconstruction. OpenAI Codex derived the binary variational and onset results and drafted the formalization. The-Anh Vu-Le directed the research. [Original paper, Section 8, p. 1346](https://doi.org/10.1007/s10955-006-9162-3)

For binary symmetric broadcasting on a regular tree the complexity of the actual posterior law vanishes exactly in the nonreconstructible phase, including criticality. The complexity is strictly negative and decreasing above the threshold, with an explicit cubic onset. It is additive for finite independent products of binary symmetric channels. The variational characterization uses color-invariant trial laws. The zero set for general reversible channels remains open.

- [Paper (PDF)](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Exact check](checks/verify.py). Run `python checks/verify.py` to compare two independent expressions for each complexity derivative on finite trial experiments and check the two-signal moment identity.
- [Lean project](lean/) and [Palomar metadata](lean/palomar/BinaryComplexityZero/formalization.yaml)
- [Standalone Palomar source archive](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)

Seven theorem proof bodies are unfinished. The draft identifies weak limits by convergence of moments on the compact magnetization interval. Its finite-product target gives the zero criterion for the coordinate sum. The manuscript proves physical additivity for the independent vector broadcast. Elaboration, kernel checking, and Comparator are deferred.
