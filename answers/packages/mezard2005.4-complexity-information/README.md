# Boundary entropy and the reconstruction complexity functional

This package addresses [mezard2005.4](../../../questions/mezard2005.4.json). Marc Mézard and Andrea Montanari ask for a reconstruction interpretation of the complexity functional and the free-energy-indexed count of pure states. OpenAI Codex derived and drafted the tree identities. The-Anh Vu-Le directed the investigation. [Original paper, Sections 3.1, 6.3, and 8](https://doi.org/10.1007/s10955-006-9162-3)

For every consistent posterior trial law, the complexity is a weighted edge mutual information minus a star total correlation. For actual tree boundaries it is exactly a difference of two sphere entropies, with a summable depth-refinement term and a constant-order entropy correction. At a fixed point it equals the decrease in Bethe entropy under the reconstruction signals. The physical state count as a function of free energy on a random regular graph remains open.

- [Paper (PDF)](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Exact check](checks/verify.py). Run `python checks/verify.py` to check finite boundary formulas and two fixed-point experiments using rational coefficients of logarithms of primes.
- [Lean project](lean/) and [Palomar metadata](lean/palomar/ComplexityInformation/formalization.yaml)
- [Standalone Palomar source archive](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)

Six main Lean theorem bodies and two probability proofs for the recursive broadcast kernel are unfinished. The Lean targets treat finitely supported signal laws and real sequences of finite-layer entropies. The manuscript includes general laws on the simplex and identifies the limiting conditional entropies using reconstruction tail observations. Lean elaboration, kernel checking, and Comparator are deferred.
