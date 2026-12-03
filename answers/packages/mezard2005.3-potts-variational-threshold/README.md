# A reversal of the Potts variational threshold ordering

This draft answers `mezard2005.3`. For five colors on the binary tree, the reconstruction threshold lies strictly above Kesten–Stigum and at or below (33/125). Negative complexity over all consistent trial laws persists to at least (4/15). The two-atom trial has uniform barycenter and both atoms have full support. Exact certificates give fourteen further parameter pairs with the same reversal.

- [Draft paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Rational certificate checker](checks/verify.py), run with `python checks/verify.py`
- [Standalone Palomar source](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)

The Lean draft pins Lean 4.37.0-rc1 and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Six proofs remain unfinished. It states the finite complexity identities and witness, the small-mass limit, the auxiliary contraction inequality and the color-invariant variant. The manuscript applies published broadcast reconstruction and nonreconstruction theorems to translate these calculations into threshold orderings. Lean and Comparator were deferred.

Marc Mézard and Andrea Montanari posed the comparison. The-Anh Vu-Le directed the research. OpenAI Codex developed the proof, exact certificates, and drafts.
