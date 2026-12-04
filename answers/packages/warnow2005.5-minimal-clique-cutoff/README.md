# A smallest certified cutoff for threshold-graph phylogenetic decomposition

Partial answer to [`warnow2005.5`](../../../questions/warnow2005.5.json). Warnow asks how to trade off the topological information in the subproblems against their maximum size and evolutionary diameter. [Original chapter, §1.5.3, pp. 1-13–1-14](https://tandy.cs.illinois.edu/dcm-chapter.pdf#page=13)

For exact additive distances, weighted quartet depth is the smallest cutoff at which the clique subtrees determine their full topology. Under short-distance distortion, the first complete dyadic closure estimates this cutoff to within the distance error. A linear feasibility search on the returned topology constructs a chordal completion with bounds on true diameter and clique size. Both the cutoff error and the observed fill-width bound are sharp.

- [Draft paper PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Original formulation and prior work](docs/SOURCES.md)
- [Draft Lean statements](lean/ThresholdCutoff/Main.lean)
- [Pinned standalone Palomar package](palomar-threshold-cutoff.tar.gz) and [metadata](lean/palomar/ThresholdCutoff/formalization.yaml)
- [Exact small-instance checks](checks/verify.py), run with `python3 checks/verify.py`

The Lean draft has seven unfinished proofs. Dyadic closure, the two exact-tree witness arguments, chordal graph realization, and polynomial-time linear programming are manuscript bridges. Lean and Comparator compilation were deferred. The guarantees concern topology and the maximal-clique decomposition. Practical gains and the behavior of arbitrary base methods remain open.

The-Anh Vu-Le directed the work. OpenAI Codex (GPT-6.2) assisted with the manuscript, exact checks, and Lean statements.
