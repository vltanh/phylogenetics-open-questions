# Lean verification

The solution at `palomar/RootDependence/Solution.lean` within the Lean project proves the profile distance formula, the exact rooted scores of both witnesses, and unique optimal tracebacks at every root in the larger witness. The profile trace search returns all optimum traces of the inductive alignment relation. Each witness input profile lacks pure gap columns, so the two columns emitted by a step identify whether the alignment consumes either or both input positions.

The solution also proves the per-merge diagonal forcing inequality, metric endpoint medians, edge subdivision, and exactness and invariance criteria for the metric-interval objective. The application of the metric interval to the down-pass, the cubic recurrence, both unrestricted exact fixture minima, threshold sharpness, and the tree-wide Fitch induction are manuscript results. The Python checker computes the unrestricted minima by exact three-row dynamic programming.

Within `lean/` or the root of the standalone archive, run `lake build` and `lake env lean scripts/Audit.lean` using the pinned toolchain. The Comparator configuration at `palomar/RootDependence/comparator.json` specifies the declarations and external kernels. The `formalization.yaml` file in the same directory maps each declaration to its manuscript statement.
