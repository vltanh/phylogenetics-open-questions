# Global and glocal score laws in a normalized gapped profile

This package addresses [eddy2008.4](../../../questions/eddy2008.4.json). Sean R. Eddy asked whether the proposed local Forward and Viterbi score distributions extend to glocal and global alignment. OpenAI Codex derived the profile and limit laws and drafted the formalization. The-Anh Vu-Le directed the research. [Original paper, Discussion, p. 11](https://doi.org/10.1371/journal.pcbi.1000069)

A normalized profile with two routes per block gives Gaussian global scores and a Brownian scan limit for glocal scores when core and target lengths grow at comparable rates. Both score types have nonlattice threshold-dependent tail rates. When target length grows exponentially in core size, the Forward average and Viterbi maximum have different large-deviation limits. The results refute the unrestricted extensions of the conjectures. Calibration for other profiles or length regimes remains open.

- [Paper (PDF)](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Exact check](checks/verify.py). Run `python checks/verify.py` to compare the window formulas and the length correction with an independent generative-state recursion for both score modes.
- [Lean project](lean/) and [Palomar metadata](lean/palomar/GlobalGlocalOdds/formalization.yaml)
- [Standalone Palomar source archive](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)

The eight main Lean proof bodies remain unfinished. The Brownian law is specified by its finite-dimensional characteristic functions, and CDF convergence is stated at continuity points. The program states the exact conditioned-score limits. The manuscript derives the raw-score transformations, tail comparisons, and explicit phase boundaries. Elaboration, kernel checking, and Comparator are deferred.
