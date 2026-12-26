# A consistency boundary for DCM-NJ+MP

Draft partial answer to [warnow2005.6](../../../questions/warnow2005.6.json).
At a specific threshold, the two correct three-taxon restrictions of
a JC69 quartet merge to a star. Exact quartet parsimony refinement
makes the whole pipeline follow maximum parsimony. The paper gives
the exact boundary between returning the true quartet and its
long-branch alternative, including the limiting tie probability.
Other threshold and refinement policies remain open.

- [Paper PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source and prior-work audit](docs/SOURCES.md)
- [Exact finite checker](checks/verify.py)
- [Lean statements](lean/palomar/DCMMP/Solution.lean) and
  [standalone pinned archive](submission.zip)

The finite checker uses Python's standard library. It verifies the
scores for all 256 site patterns, an exact rational witness, and
64 exact parameter and threshold cases. Eight Lean proofs remain
unfinished. The general graph realization of SCM and the global
tree assembly step of the distance filter remain manuscript
bridges. Lean and Comparator compilation were deferred.

Tandy Warnow posed the question. The-Anh Vu-Le directed the work,
and OpenAI Codex drafted the proofs, checks, paper and Lean.
