# Certified larger-radius SNAP refinement

Answers `whelan2007.1` with an exact finite-grid algorithm and a continuous
likelihood certificate on a compact local region. The retained orphan
subtrees supply fixed likelihoods at their attachment points. The core
substitution model and admissible edges are specified inputs.

- [Draft paper](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source and theorem audit](docs/statement-map.md)
- [Exact synthetic checks](checks/verify.py)
- [Draft Lean](lean/SnapBounds/Main.lean) and [Palomar metadata](lean/palomar/SnapBounds/formalization.yaml)
- [Standalone source archive](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS)

Run `python3 checks/verify.py`. The reference implementation uses exact
arithmetic on a fixed CFN parameter grid for the search and includes
three-state equal-input checks for the pairwise bound. The paper's
finite-grid recurrence applies to nonnegative kernels, including parameter
menus with several choices. It spells out a uniform accuracy certificate
for continuous branch boxes.

Eleven Lean proofs remain unfinished. Lean and Comparator compilation were
deferred. Larger-radius runtime on empirical Leaphy inputs remains untested.
The instance counts exclude the work of generating conditional vector fronts.
Simon Whelan introduced the neighborhood and posed the question.
The-Anh Vu-Le directed the research. OpenAI Codex assisted the work.
