# Which balance-value metaconcepts are clade-size statistics?

This draft addresses [bauman2026-basis.1](../../../questions/bauman2026-basis.1.json) for first-order balance-value and clade-size metaconcepts on rooted binary trees.

At fixed leaf count, a daughter toll is constant precisely when it is a telescoping size potential. The draft gives the exact daughter-profile polytope, its realizable integer points and explicit affine rank witnesses. A balance-value toll admits a clade-number representation precisely when its interior values are quadratic plus parity and a constant, with one free endpoint at the largest possible daughter imbalance. The endpoint is the presence of an ((n-1))-clade. These identities determine the joint contrast dimension and covariance rank under every full-support distribution.

- [Draft paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source and prior work](RESEARCH_NOTE.md)
- [Exact coefficient conversion](code/metaconcepts.py) and [verification](VERIFICATION.md)
- [Standalone Palomar archive](palomar-source.zip) and [checksum](palomar-source.sha256)
- [Draft Lean model](lean/MetaconceptTolls/Model.lean) and [Palomar metadata](lean/palomar/MetaconceptTolls/formalization.yaml)

Daniel J. Bauman and Noah A. Rosenberg posed the question. The-Anh Vu-Le directed this work. OpenAI Codex drafted the proof, code, checks and Lean statements. Nine Solution proofs are unfinished. Lean and Comparator were deferred.
