# Exact projections and convex geometry for dated phylogenetic time trees

Partial answer to [gavryushkin2016.7](../../../questions/gavryushkin2016.7.json).

The metric counts the moving attachment and label date separately for a sampled ancestor. Projection is quadratic for fixed dates and polynomial in the input bit length for adjustable rational dates. Efficient computation of general geodesics remains open.

In the completion using expanded internal-event and sampling-date coordinates, arbitrary dated trees and sampled ancestors form a closed convex CAT(0) subspace of ordinary Euclidean time-tree space times the Euclidean date orthant. Their intrinsic distance is exactly

\[
d((T,\ell),(S,m))^2=d_t(T,S)^2+\sum_u(\ell_u-m_u)^2.
\]

The unique geodesic combines the ordinary time-tree geodesic with linear date interpolation. General distance, geodesic and mean computation therefore reduce exactly to ordinary Euclidean `t`-space. The all-zero date slice gives the reverse reduction.

For **fixed dates**, replace each distinct-label MRCA height by

\[
h_{R_\ell(T)}(u,v)=\max\{h_T(u,v),\ell_u,\ell_v\}.
\]

This is the unique nearest feasible tree, even when the nearest point changes topology. A supporting-tree certificate computes the projection and exact squared distance in **O(n²)** operations. The map is nonexpansive and satisfies the joint stability bound.

\[
d_t(R_\ell T,R_m S)^2\le d_t(T,S)^2+\|\ell-m\|_2^2.
\]

## Computation

The input has integer labels and nonnegative rational ages measured from one fixed origin. The tree is the pendant extension to time zero. Trimming it to the returned dates gives sampled ancestors at labels with zero pendant lengths. Equal times and coincident marks are allowed.

```bash
python checks/projection.py --demo
python checks/projection.py --joint --demo
python checks/projection.py < input.json
```

```json
{"tree":{"time":"5","children":[{"time":"2","children":[0,1]},2]},
 "dates":{"0":"0","1":"7","2":"1"}}
```

With fixed dates the demo changes `((0,1)_2,2)_5` into `((0,2)_5,1)_7`, with label `1` a sampled ancestor and exact squared distance `25`. Output includes the support edges, original edge times, date thresholds and clipped coordinates.

With `--joint` the same input gives dates `(0,9/2,1)` and squared distance `25/2`, shared equally between the tree and date terms. The solver computes optimal sets of labels with dates at or above each queried cutoff. A scaled integer search locates each threshold exactly.

## Verification

See the [paper](docs/paper.pdf), [formal statements](THEOREMS.md), [model sources](RESEARCH.md) and [rational checks](verification/README.md). The [local project paths](SUBMISSION.md) identify the comparison configuration.

```bash
python checks/verify.py
python lean/scripts/sync_submission.py --check
python checks/package_check.py
cd lean
lake build
lake env lean scripts/Audit.lean
```

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.
