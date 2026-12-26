# Fundamental cycles for level-based phylogenetic networks

The characterization question `suzuki2026.2` appears in Section 7 of [Suzuki](https://doi.org/10.1007/s11538-026-01789-y).

A rooted almost-binary network has a support of level at most $k$ exactly when some spanning arborescence passes the following test. At each original nonleaf with no outgoing tree arc, choose one of its one or two missing outgoing arcs. Join two choices when their fundamental tree paths share an **edge**. Every component of the selected overlap graph must have at most $k$ vertices. This also gives explicit forbidden selections of size $k+1$ for a fixed arborescence.

At level one these are 2-SAT clauses. The solver works independently on each input block. With $m_B$ arcs in block $B$ and $s_B$ reticulations with no parent of outdegree one, the running time is $O(\sum_B m_B^3 2^{s_B})$. On binary inputs the bound is $O^*(2^{m/3})$ for $m$ arcs, where $O^*$ suppresses polynomial factors. The reported enumeration bound is $O(m\cdot 1.3248^m)$. The faster base is for binary level-one decision. The path characterization covers all $k$ and permits degree-four vertices.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex).
- [Source audit](SOURCE_AUDIT.md).
- [Exact solver](checks/recognize.py) and [test suite](checks/verify.py).
- [Definitions](lean/SupportCycleSearch/Defs.lean), [theorem targets](lean/SupportCycleSearch/Main.lean), and [standalone Palomar source archive](submission/palomar-submission.tar.gz) with [SHA-256](submission/SHA256SUMS).

```sh
python3 checks/verify.py
python3 checks/recognize.py network.json
```

The solver takes a JSON object with an integer `root` and an `arcs` array of ordered integer pairs. It returns a Boolean feasibility result and the arcs of a support when feasible. Both scripts use the Python standard library. Exact checks enumerate all support networks and allowable spanning arborescences in the small test cases, using induced subgraph connectivity as the independent level oracle. The test suite also covers a forced level-two rejection, cycles meeting at a degree-four articulation, and a chain of binary blocks.

Lean proves the connected-subset and pairwise constraints, arc-deletion monotonicity, support validity from a selected arborescence, and the binary arc budget. The manuscript proves the fundamental-cycle correspondence, block factorization, and algorithmic bounds. Run `lake build` and `lake env lean scripts/Audit.lean` from `lean`.

Takatora Suzuki posed the question. The package is licensed under Apache-2.0.
