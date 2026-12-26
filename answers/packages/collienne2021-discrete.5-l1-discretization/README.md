# The limit of discrete coalescent distances

The natural unit-cost grid converges to the intrinsic ℓ₁ metric on the ranked time-tree chambers. The package gives an exact quadratic algorithm for that metric, an exact grid decomposition and a sharp corrected rounding bound. Its Euclidean bounds and explicit chord certificates give partial progress on question `collienne2021-discrete.5`. Arbitrarily accurate approximation of the original intrinsic Euclidean metric remains open.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Standalone archive](submission.zip) · [Archive checksum](submission.sha256)

Run `python3 algorithm/tspace_l1.py` from the package root for an example. In Python, call `solve(source, target)` with leaf labels `0, …, n-1` and branches `(time, left, right)`. Use integers or fractions for the time coordinates. The default returns the exact intrinsic ℓ₁ distance. Call `euclidean_certificate` to obtain the squared chord lengths and the corresponding Euclidean upper bound.

From `lean/`, run `lake build` with the pinned toolchain and Mathlib revision. All 125 original theorem statements pass Lean, NanoDa and verified Con-Ron. The metric identification uses the published shortestness of integer FindPath+ for the fixed ranked schedule as a premise. The formalization proves the unit-walk bridge, finite-walk transfer, rounding, sharp comparisons and invariance under tied refinements.

Check the bundle with `sha256sum -c submission.sha256`. After extraction, run `sha256sum -c MANIFEST.sha256` from the package directory. Rebuild with `python3 checks/package.py`.
