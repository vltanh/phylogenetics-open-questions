# Output-sensitive successors for pair-projected alignment

**Literature and Claimed for `carrillo1988.2`.** The MSA program implemented Carrillo and Lipman's proposed use of pairwise projections to reduce a multidimensional alignment search. This package gives an output-sensitive way to generate the legal columns at each visited cell, including for disconnected pair regions. [Lipman, Altschul and Kececioglu (1989)](https://doi.org/10.1073/pnas.86.12.4412).

Each missing pair increment is an implication or a conflict. The implication closure of required bits decides whether a partial column can be completed. With k rows, R reachable cells and E admissible nonzero arcs, generating the searched lattice and its entire optimal traceback graph takes O(k³(R+E)) expected word operations after pair preprocessing. The paper charges failed partial choices, tuple construction, searches, sorting by a topological queue and pairwise scores. A deterministic dictionary variant is given separately.

[Paper PDF](docs/paper.pdf) · [LaTeX source](docs/paper.tex) · [Prior work and credits](docs/CREDITS.md)

## Implementation

Calling `align(strings)` in `checks/align.py` builds guaranteed Carrillo–Lipman bands using unit pairwise edit scores and a feasible upper bound. It returns the optimum and all tied paths in a DAG. The caller may instead supply arbitrary pair-cell sets. For these the returned optimum is relative to the supplied constraints. Calling `successors(cell, lengths, bands)` enumerates each legal nonzero mask once at an admissible current cell.

`python3 checks/verify.py` passed all 4,096 three-row systems of local pair bands and endpoint restrictions, 84 complete traceback-language comparisons, and a 30-row diagonal instance with 21 reachable cells and 20 edges. Explicit traceback enumeration can be exponential.

## Lean and Palomar

Eight local solution declarations compiled on Lean/Mathlib v4.36.0. The axiom audit passed for 64 declarations. The challenge contains the intentional benchmark holes. Comparator accepts all eight targets under con-ron, NanoDa and Lean. Every original Lean file and configuration is unchanged.

| Paper | Lean targets |
| --- | --- |
| Theorem 1, projection budget | `pair_budget` |
| Theorem 2, admissible local moves and paths | `local_iff`, `edge_iff`, `path_iff` |
| Theorem 3, Horn completion and enumeration | `prefix_iff`, `enumerate_iff` |
| Theorem 4, prefix count and diagonal family | `prefix_bound`, `diagonal_moves` |

The code proves the path sets agree, and proves the combinatorial prefix bound used in the runtime analysis. The paper supplies the implementation-level cost accounting. Run `lake build` and `lake env lean scripts/Audit.lean` in `lean/`. [Challenge](lean/palomar/ProjectionMoves/Challenge.lean), [solution](lean/palomar/ProjectionMoves/Solution.lean), [registry metadata](lean/palomar/ProjectionMoves/formalization.yaml).

[Source review and exact scope](docs/VERIFICATION.md) · [Review packet](SUBMISSION.md) · [Checked standalone archive](submission.zip).
