# Dated time trees: exact product geometry and nearest projections

**Question:** `gavryushkin2016.7` · **Status:** **Partial** · **Research claims, source-reviewed Lean draft; no compilation.**

For the explicitly defined completion using expanded internal-event and sampling-date coordinates, arbitrary dated trees and sampled ancestors form a closed convex CAT(0) subspace of ordinary Euclidean time-tree space times the Euclidean date orthant. Their intrinsic distance is exactly

\[
d((T,\ell),(S,m))^2=d_t(T,S)^2+\sum_u(\ell_u-m_u)^2.
\]

The unique geodesic combines the ordinary time-tree geodesic with linear date interpolation. General distance, geodesic and mean computation therefore reduce exactly to ordinary Euclidean `t`-space. The all-zero date slice gives the reverse reduction. This does **not** settle the remaining general polynomial geodesic problem.

For **fixed dates**, there is an explicit practical algorithm: replace each distinct-label MRCA height by

\[
h_{R_\ell(T)}(u,v)=\max\{h_T(u,v),\ell_u,\ell_v\}.
\]

This is the unique nearest feasible tree, even when the nearest point changes topology. A supporting-tree certificate computes the projection and exact squared distance in **O(n²)** operations. The map is nonexpansive, and even satisfies joint stability:

\[
d_t(R_\ell T,R_m S)^2\le d_t(T,S)^2+\|\ell-m\|_2^2.
\]

## Model and scope

Dates are nonnegative ages from one fixed external origin. We retain zero edges, multifurcations and coincident labelled marks as boundary points. A sampled ancestor is encoded by extending its pendant label to time zero, then recovered by trimming to its date. At a moving ancestor stratum, an attachment time and its equal label date are two expanded coordinates; their common velocity contributes twice its square. This is the chosen metric, not an identification with every convention for counting reduced physical nodes. The fixed-date model has no moving-date ambiguity.

The efficient nearest-point algorithm projects onto one fixed-date fiber. It is not a nearest-point algorithm onto the whole variable-date space, where dates may also move.

## Prior work

The source already proposed extending `t`-space. Gavryushkin's 2016 GSA presentation announced sampled-ancestor coordinates and the discrete SANNI graph; later ranked and discrete metrics provide other partial developments. We do not claim those ideas as new. The proposed new results are the continuous metric projection, its certificate and joint stability, the leaf-parent-time concavity theorem, and the resulting exact product geometry. See [RESEARCH.md](RESEARCH.md) for the repository and primary-source audit.

The spectral calibration and common supporting-tree construction are credited to repository [PR #307](https://github.com/vltanh/phylogenetics-open-questions/pull/307), concerning a different question. Their needed mathematical argument is included in this paper; local Python utilities are attributed copies, so this package does not require another directory.

## Use the exact algorithm

```bash
python checks/projection.py --demo
python checks/projection.py < input.json
```

Input uses nested nodes, integer labels, and rational strings:

```json
{"tree":{"time":"5","children":[{"time":"2","children":[0,1]},2]},
 "dates":{"0":"0","1":"7","2":"1"}}
```

The demo changes `((0,1)_2,2)_5` into `((0,2)_5,1)_7`, with label `1` a sampled ancestor and exact squared distance `25`. Output includes the support edges, original edge times, date thresholds and clipped coordinates.

## Deliverables and verification

- [Draft paper](docs/paper.pdf), with [LaTeX source](docs/paper.tex).
- [Theorem map](THEOREMS.md), recording the exact formal boundary and 32 target interfaces.
- [Lean project](lean/DatedProjection.lean), with independent Challenge and complete Solution replay under `lean/palomar/DatedProjection/`.
- [Verification record](verification/README.md) and exact rational tests in `checks/verify.py`.
- [Submission instructions](SUBMISSION.md), deterministic `submission.zip`, SHA-256 manifest and archive checksum.

```bash
python checks/verify.py
python lean/scripts/sync_submission.py --check
python checks/package_check.py
```

The mathematical derivation and principal Lean interfaces were independently reviewed by collaborating agents. Canonical modules and Solution contain no intentional proof holes or custom axioms. Challenge has 32 intentional target placeholders. Source synchronization is checked literally. **Lean parsing, elaboration, compilation, kernel/axiom checking, Comparator/NanoDa, human specialist review and external Palomar submission have not been performed.** No end-to-end Lean implementation of the geometric tree-space foundations is claimed.
