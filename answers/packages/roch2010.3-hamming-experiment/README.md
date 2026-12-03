# Exact Hamming counts and short phylogenetic alignments

This partial answer to `roch2010.3` treats unrestricted inference from the complete, exact Hamming matrix in the Jukes–Cantor model and other finite symmetric models. It recovers the partition of the leaves at every site by linear algebra, then randomly restores the site order and state names. At logarithmic sequence length, the resulting experiment has the same optimal vanishing-error leading constants as alignment input. The bound holds with exponentially small error in the sublinear regime at fixed alphabet size and a fixed lower bound on terminal emission probabilities.

- [Draft paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Exact decoder](checks/decode.py) and [replay](checks/verify.py), run with `python checks/verify.py`
- [Standalone Palomar source](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)

The Lean draft pins Lean 4.37.0-rc1 and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Four theorem proofs remain unfinished. Lean elaboration, compilation and Comparator were deferred. The manuscript supplies the decoder operation count and the minimax corollary. The Lean declarations model the conditional product law and finite risk transfer.

Sébastien Roch posed the question. The-Anh Vu-Le directed the research. OpenAI Codex derived the proof and prepared the drafts. The decoder reuses row elimination from the related `roch2008.2` package.
