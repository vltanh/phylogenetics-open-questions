# Topology identification for two-component general Markov quartet mixtures

This package addresses [rhodes2012.4](../../../questions/rhodes2012.4.json). Binary general Markov mixtures have open ambiguity between two different unordered topology pairs. For every alphabet of at least three states, the manuscript gives explicit positive-radius neighborhoods in which the pair is identifiable, including fully positive generating parameters. The larger-alphabet generic problem remains open. The numerical parameters belong to a separate question.

- [Research draft in TeX](docs/paper.tex) and [PDF](docs/paper.pdf).
- [Exact checks](checks/verify.py) reproduce the binary Jacobian minor modulo a prime and the rank and normalization of the stochastic witnesses. They also check positive-pendant perturbations of all three possible pairs in three and four states. Run with the Python standard library, version 3.10 or later.
- [Topology certificate](checks/certify.py) accepts an exact probability estimate and a coordinate error bound. It computes a rational neighborhood test and can return an unresolved result.
- [Draft theorem map](docs/theorem-map.tsv) and [standalone Palomar source archive](palomar-source.zip). Four Lean proofs are unfinished. Lean and Comparator compilation were deferred. The inverse-function and support arguments are given in the manuscript. The finite-sampling bound and continuous-time binary corollary are manuscript-only.

John A. Rhodes and Seth Sullivant posed the question. The-Anh Vu-Le directed the research. OpenAI Codex developed the proof, exact checks and Lean draft. A separate OpenAI Codex agent independently checked the mathematical argument.
