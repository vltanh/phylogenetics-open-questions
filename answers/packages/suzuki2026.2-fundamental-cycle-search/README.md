# Fundamental cycles for level-based phylogenetic networks

Draft answer to `suzuki2026.2`, the characterization question in Section 7 of [Suzuki](https://doi.org/10.1007/s11538-026-01789-y).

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

The solver takes a JSON object with an integer `root` and an `arcs` array of ordered integer pairs. It returns a Boolean feasibility result and the arcs of a support when feasible. Both scripts use the Python standard library. Exact checks enumerate all support networks and allowable spanning arborescences in the small test cases, using induced subgraph connectivity as the independent level oracle. The test suite also covers a forced level-two rejection, cycles meeting at a degree-four articulation, and 2,000 consecutive binary blocks.

Lean 4 is pinned to `v4.37.0-rc1` and mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. All five theorem targets have unfinished proofs. Lean and Comparator checks are deferred. The manuscript gives the algorithm and its runtime proof.

Takatora Suzuki posed the question. The-Anh Vu-Le directed the research. OpenAI Codex (GPT-6.2) assisted with the source audit, proofs, exact solver, checks and Lean draft. The package is licensed under Apache-2.0.
