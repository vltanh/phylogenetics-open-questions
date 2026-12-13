# Refining fragment placements with anchored distances

Draft answer to [smirnov2021.3](../../../questions/smirnov2021.3.json),
posed by Vladimir Smirnov and Tandy Warnow in the conclusion of their
2021 paper. With an exact metric backbone and correct placement edges,
two anchor distances determine each fragment's attachment coordinate and
depth. A graph criterion gives every feasible root split of a group at
the same coordinate. Recursion recovers the unique binary refinement
or constructs two feasible alternatives. Under the stated common
stationary JC69 model, the latter share the full joint distribution of
the observed coordinates for each site mask.

- [Draft PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Exact checker](checks/verify.py), run with `python checks/verify.py`
- [Draft Lean](lean/) and [standalone Palomar archive](fragment-refinement-palomar.zip)

The checker compares the topology test to exhaustive binary tree
feasibility over 2,160 masks on up to six leaves. Large-data empirical
behavior, alignment error, and uncertainty in placement edges are outside
the proved model. OpenAI Codex developed the draft and checker under
vltanh's direction. Lean and Comparator compilation were deferred.
