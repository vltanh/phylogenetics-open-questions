# An exact production QUBO for maximum quartet support

This package answers `quanta.1` for QUANTA's proposed ASTRAL target. The QUBO computes the exact weighted quartet support optimum for the supplied allowed split family, including the unrestricted family if it is provided in full. It uses one logical bit per retained cluster production and includes a feasible decoder, an incumbent-gap penalty, and exact nearest-tree repair.

- [Draft paper (PDF)](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source and prior-work audit](RESEARCH_NOTE.md)
- [Exact coefficient and decoder reference](code/astral_qubo.py) and [verification record](VERIFICATION.md)
- [Lean model](lean/AstralQubo/Model.lean), [Palomar metadata](lean/palomar/AstralQubo/formalization.yaml), and [standalone source archive](palomar-source.zip)

Run `python checks/verify.py` from this directory with Python 3.10 or later. The standard-library implementation runs offline. Lean and Mathlib use the immutable revisions in `lean/lean-toolchain` and `lean/lake-manifest.json`. Lean and Comparator were deferred, and the seven Solution proofs remain unfinished.

Niloy Kumar Mondal and Md. Shamsuzzoha Bayzid posed the question. The-Anh Vu-Le directed this contribution. OpenAI Codex developed the proofs, reference implementation, checks and Lean statements.
