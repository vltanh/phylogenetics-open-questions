# Compact polytope propagation and vertex enumeration

The draft represents a full polytope propagation circuit by one linear system without expanding shared subcircuits. It gives exact output-polynomial vertex enumeration when all but a fixed number of coordinates are two-valued on the vertices. A reduction from Simple Max Cut shows why a bound that depends only on circuit size and the final vertex list cannot hold for general layered path models unless P = NP.

- [Draft paper (PDF)](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source comparison and limits](RESEARCH.md)
- [Executable finite replay](checks/verify.py)
- [Lean statements](lean/CompactPropagation/) and [standalone Palomar source](submission/README.md)

Run `python3 checks/verify.py` to check 140 shared circuits, 130 mixed-coordinate hulls and 153 layered Max Cut instances. The replay uses exact integer or rational arithmetic and no external Python dependencies.

Lean `v4.37.0-rc1`, Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` and all transitive revisions are pinned. Seven Lean proofs remain unfinished. Compilation and Comparator execution are deferred.

Lior Pachter and Bernd Sturmfels posed the question. The-Anh Vu-Le directed this work. OpenAI Codex drafted the arguments, checks and Lean statements.
