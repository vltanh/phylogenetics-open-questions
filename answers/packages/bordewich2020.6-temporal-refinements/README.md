# Refinement search for temporal networks on multifurcating trees

**Partial** for `bordewich2020.6`. Given rooted trees on the same leaf set, the manuscript constructs a minimum-rank temporal tree-child network in fixed-parameter time in the rank budget, maximum outdegree, and maximum number of multifurcations on any root-to-leaf path. It permits any number of input trees and treats both strictly binary networks and networks with multi-parent reticulations. In the latter convention the rank charges excess indegree.

A related result gives small negative subprofiles when each input has a bounded list of binary refinements. The star of individually requested cherries has optimum m−1 in the multi-parent model and has no binary temporal witness for m≥3. Whether rank and degree alone suffice for every profile remains open.

- [Paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Theorem and check audit](docs/REPORT.md) and [sources](docs/CREDITS.md)
- [Lean definitions](lean/TemporalRefinement/Defs.lean), [results](lean/TemporalRefinement/Results.lean), and [Palomar source](lean/palomar/TemporalRefinement)
- [Constructive small-instance solver](checks/temporal.py) and [checks](checks/verify.py)

Run `python checks/verify.py` from the package root. The finite solver uses exhaustive cherry picking for its binary-input oracle. All nine library proof obligations are explicit. Lean compilation was deferred.
