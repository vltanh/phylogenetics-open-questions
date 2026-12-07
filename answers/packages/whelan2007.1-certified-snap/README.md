# Certified larger-radius SNAP refinement

The finite-grid algorithm profiles binary reconnections of a partial SNAP core. The exterior orphan subtrees supply fixed likelihood messages at their attachment points. Site blocks, pairwise distances and binary moments give likelihood bounds for branch-and-bound. Compact branch-length boxes admit a likelihood tolerance certificate when feasible evaluations have certified enclosures.

- [Draft paper](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source and theorem audit](docs/statement-map.md)
- [Exact synthetic checks](checks/verify.py) and [independent finite-menu checks](checks/independent.py)
- [Lean proofs](lean/SnapBounds/Main.lean) and [Palomar metadata](lean/palomar/SnapBounds/formalization.yaml)
- [Standalone source archive](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS)

Run `python -B checks/verify.py` and `python -B checks/independent.py` from the package root. The search fixture uses fixed CFN fidelities. The independent check exercises multiple kernels, soft messages and a three-state model with distinct spectral modes. The reported topology counts start from a shared best-scoring incumbent and exclude the work of generating conditional-vector fronts. Empirical runtime in Leaphy remains open.

Lean verifies the finite bounds and search invariants in the statement map. In the extracted package, enter `lean/` and run `lake build`, `lake env lean Audit.lean` and `lake env lake comparator --config=palomar/SnapBounds/comparator.json`.

Simon Whelan introduced the neighborhood and posed the larger-radius question. The-Anh Vu-Le directed the research.
