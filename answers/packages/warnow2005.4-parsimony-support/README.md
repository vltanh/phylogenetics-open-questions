# Exact character supports for optimal parsimony refinement

A draft answer for **warnow2005.4**. The input is an unrooted, partially resolved tree and complete unordered characters with unit change costs. The algorithm returns a binary refinement of minimum total parsimony score. All characters use the same refinement.

A directed Fitch computation finds all sets that can occur at each side of a scaffold edge. It tests exactly which local resolutions can affect each character, with other resolutions fixed. Joining each character's support into a clique gives an interaction graph. Exact min-sum elimination is fixed-parameter tractable in the graph's treewidth, the scaffold's maximum degree, and the number of states per character. The reference implementation uses min-degree ordering and reports its actual induced width. It has no data-dependent speed guarantee outside the parameterized bound.

The manuscript gives the full argument and compares it with the published bounded-character algorithm of Wu, Moulton, and Steel and the repository's degree-four path draft.

- [Draft manuscript](docs/paper.pdf) and [TeX](docs/paper.tex).
- [Executable exact reference](checks/solve.py) and [exhaustive checks](checks/verify.py).
- [Lean draft](lean/) and [standalone Palomar source archive](submission/palomar-source.zip).
- [Statement map and limits](docs/FORMALIZATION.md).

The executable checks cover 8,480 refinement–site pairs scored by exhaustive ancestral assignment, 208 exact support sets, 32 finite factor-table instances, and a width-zero family with 128 distinct characters and 128 polytomies.

Run from this directory:

```sh
python checks/verify.py
python checks/solve.py checks/example.json
cd submission
sha256sum -c palomar-source.sha256
```

The Lean draft pins Lean v4.37.0-rc1 and Mathlib at commit 31ce06eaadf4a200c0e1407c5f10953cf606b8f8. Lean elaboration and Comparator execution are deferred. Six unfinished proofs are marked with `sorry` in each copy of the theorem statements. No Palomar registration is claimed.

Tandy Warnow posed the problem. The-Anh Vu-Le directed the work. OpenAI Codex developed the argument and drafted the manuscript, code, and formalization.
