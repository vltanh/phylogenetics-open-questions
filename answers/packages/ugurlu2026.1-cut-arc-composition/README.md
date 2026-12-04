# Soft Tree Containment by cut-arc composition

This package answers `ugurlu2026.1` affirmatively for the source's asymmetric Soft Tree Containment. The reduction applies to every rooted network, and the resulting polynomial superclass includes networks with arbitrary mixtures of tree-child and binary reticulation-visible components.

- [Draft paper (PDF)](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source and prior-work audit](RESEARCH_NOTE.md)
- [Exact component projection and witness composition](code/soft_containment.py) and [verification record](VERIFICATION.md)
- [Lean model](lean/SoftContainment/Model.lean), [Palomar metadata](lean/palomar/SoftContainment/formalization.yaml), and [standalone source archive](palomar-source.zip)

Run `python checks/verify.py` from the package root with Python 3.10 or later. The standard-library reference includes an exhaustive small-instance local oracle and supports a polynomial local solver callback. Lean and Comparator were deferred. The six Lean solution statements have unfinished proofs. The Lean and Mathlib revisions are pinned in `lean/lean-toolchain` and `lean/lake-manifest.json`.

Erdem Ugurlu and Louxin Zhang posed the question. The-Anh Vu-Le directed this contribution. OpenAI Codex developed the proof draft, reference code, checks and Lean statements.
