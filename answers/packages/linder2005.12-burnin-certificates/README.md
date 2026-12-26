# Adaptive, certified burn-in for phylogenetic MCMC

This draft addresses [linder2005.12](../../../questions/linder2005.12.json). An exact posterior mark remains valid with predictable envelope adaptation, and a running failure budget controls missing that mark. JC69 fidelity coordinates allow certified envelopes under unbounded branch-length priors. Enclosing only part of tree space can still certify an approximate posterior start if its complement has small certified posterior mass. A five-taxon NNI example records the limits of a local trace.

- [Draft PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Primary sources and prior-work audit](docs/SOURCES.md)
- [Exact JC69 enclosure code](jc69_envelopes.py) and [finite checks](checks/verify.py)
- [Lean source](lean/BurnInCertificates/Main.lean) and [Palomar metadata](lean/palomar/BurnInCertificates/formalization.yaml)

The Python enclosure code uses rational fidelity endpoints and returns certified site and whole-alignment bounds. The checker uses an exact finite adaptive example and enumerates the five-taxon NNI proposal graph. A complete continuous-space production sampler would also need exact conditional prior sampling or suitably certified numerical primitives. General mixing efficiency and substitution models are outside the demonstrated implementation.

The standalone source project is rooted at **lean/**. It pins all dependencies. Eight mathematical proofs remain unfinished. The finite draft states the mark decomposition, prefix-product risk bound, fixed-kernel contraction, region error, JC transition and likelihood bounds, and the finite hidden-mode obstruction. The manuscript gives the general measure-space argument and the link from JC transitions to leaf patterns. Lean compilation, kernel verification, and Comparator replay were deferred.

C. Randal Linder and Tandy Warnow posed the question. The manuscript credits the existing regeneration, interval sampling, and mixing theorems. The-Anh Vu-Le directed the project work. OpenAI Codex developed the adaptive certificate, examples, and draft package.
