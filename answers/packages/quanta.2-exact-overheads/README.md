# Direct QUBO coefficients and reusable clique batches for QUANTA

This package advances `quanta.2`. It extends direct QUBO construction to incomplete gene trees, identifies when the original quartet-file recursion agrees with such a construction, and gives logical and request-count guarantees for reusing one clique embedding across ready subproblems.

- [Draft paper (PDF)](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source and prior-work audit](RESEARCH_NOTE.md)
- [Exact coefficient reference](code/direct_qubo.py), [batching and embedding reference](code/reuse.py), and [verification record](VERIFICATION.md)
- [Lean model](lean/QuantaOverheads/Model.lean), [Palomar metadata](lean/palomar/QuantaOverheads/formalization.yaml), and [standalone source archive](palomar-source.zip)

Run `python checks/verify.py` from this directory using Python 3.10 or later. The standard-library reference uses no remote solver. Lean and Mathlib use the immutable revisions in `lean/lean-toolchain` and `lean/lake-manifest.json`. Lean and Comparator were deferred, and all seven Solution proofs remain unfinished.

Niloy Kumar Mondal and Md. Shamsuzzoha Bayzid posed the question. The-Anh Vu-Le directed the work. OpenAI Codex developed the manuscript, proof argument, code, checks and Lean statements.
