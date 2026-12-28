# ClusterCuts

Run `lake build` followed by `lake env lean scripts/Audit.lean` in this
directory. The default build includes both comparison modules. The
[Challenge](palomar/ClusterCuts/Challenge.lean) imports only definitions.
The [Solution](palomar/ClusterCuts/Solution.lean) applies the library
theorems. The audit checks transitive axiom dependencies throughout
the proof library and Solution.

The [comparison configuration](palomar/ClusterCuts/comparator.json) and
[proof map](palomar/ClusterCuts/formalization.yaml) identify the targets.
The internal threshold and its rounded boundary are in `ER` and
`Boundary`. The block model limits are in `SBM`, `Recovery` and `Pair`.
`Calibration` bounds the probability of splitting a fixed homogeneous
cluster conditional on its edge count and under independent sampling.

The Gaussian comparison for simultaneous boundary cuts, the shifted
square-root window and the numerical test illustrations are manuscript
arguments. No empirical accuracy guarantee is assumed for a clustering
learned on the test graph.
