# Terminal observation masks in pairwise evolutionary alignment

This draft addresses catalogue question thorne1992.7. Thorne, Kishino and Felsenstein asked how to handle terminal gaps caused by decisions about what part of a sequence to collect. [Original question, Section 5, p. 15](https://doi.org/10.1007/BF00163848)

The existing TKF91 draft composes an evolutionary pair HMM with two three-state crop channels and computes the likelihood of the observed strings. This extension allows a general finite-state full-alignment source and crop channels. It supplies an explicit posterior algorithm and an identifiability counterexample. [Earlier catalogue draft, PR #788](https://github.com/vltanh/phylogenetics-open-questions/pull/788)

An evolutionary pair HMM generates an alignment of the full strings. A separate finite-state channel for each string retains a contiguous interval. Given the two observed strings, a forward–backward calculation assigns each observed residue three posterior probabilities for its counterpart: observed, absent from the full alignment column, or present but outside the sequenced interval. At fixed model sizes the calculation takes $O((m+1)(n+1))$ arithmetic operations. A two-residue example gives identical observed distributions and different censoring probabilities, so the observations alone cannot generally determine the collection parameters.

The paper gives the recurrence, proof, example and literature comparison. Kolbe and Eddy’s existing trCYK algorithm explicitly models truncation when aligning a single RNA sequence to a covariance model. The draft handles two unaligned strings with independently specified finite-state channels. The result does not cover arbitrary collection protocols or jointly estimate their unknown parameters. [Kolbe and Eddy (2009), §§2.1–2.3](https://doi.org/10.1093/bioinformatics/btp154)

- [Draft paper](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Exact rational implementation](checks/terminal_observation.py) and [exhaustive checks](checks/verify.py)
- [Lean draft](lean/TerminalObservation/Main.lean) and [statement audit](docs/REPORT.md)
- [Standalone Palomar source package](submission.zip) and [SHA-256](submission.sha256)

From this directory, run python checks/verify.py for the executable checks and python checks/package.py --check to verify the archive. Lean compilation was deferred. Three library proofs remain unfinished.
