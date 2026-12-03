# Gaussian Yule balance scores by contraction

This draft answers `blum2006.1`. A bounded-toll contraction argument permits dependence of the root toll on the realized daughter trees. It gives the joint Gaussian law for the B1 and Fusco–Cronk scores and both Purvis tree means. Six equal-height eight-leaf trees prove nondegeneracy in every nonzero linear direction.

- [Draft paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Exact checks](checks/verify.py), run with `python checks/verify.py`
- [Standalone Palomar source](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)

Exact checks cover 2,056 ordered shapes, 197 size-toll identities and the rank-five replacement witness. The Lean project pins Lean 4.37.0-rc1 and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Five proofs remain unfinished. Lean and Comparator were deferred.

Michael G. B. Blum, Olivier François and Svante Janson posed the question. The-Anh Vu-Le directed the research. OpenAI Codex developed the proof, checks and drafts.
