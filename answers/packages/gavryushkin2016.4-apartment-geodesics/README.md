# Exact Euclidean time-tree geodesics from spectral flag certificates

**Question:** `gavryushkin2016.4`, Problem 16 of Gavryushkin–Drummond (2016).  
**Result status: Partial.** The general Euclidean `t`-space problem remains open here.

This package gives a **canonical lower bound for every pair of time trees and a complete polynomial-time test for its attainment**. A basis adapted to the two endpoint partition flags defines a candidate straight spectral chord. The algorithm checks exactly whether every threshold subspace is a valid partition subspace. Acceptance returns the unique globally shortest path and exact distance. Rejection returns a concrete invalid prefix and certifies that the true distance is strictly larger than the bound. The general test uses `O(n⁵)` rational field operations and polynomial bit complexity.

A faster special case applies whenever the input clades share a supporting spanning tree on the taxa. **Every pair with one caterpillar endpoint belongs to this class**, for arbitrary numbers of taxa. The same method computes global Fréchet means of samples with common support. The generalized flag test strictly extends this special case.

Given a supporting graph tree `G`, assign to each edge `{u,v}` the time of `MRCA(u,v)` in each input. The `t`-space distance is exactly the Euclidean distance between these vectors. Interpolating the vectors and reconstructing by connected components gives the full globally shortest path. A maximum-weight spanning-tree calculation recognizes the class in `O(m n²)` elementary operations for `m` inputs on `n` taxa. Compact pair paths have `O(n)` entries; explicit chamber changes have at most `binomial(n−1,2)` isolated events.

The proof constructs a global spectral map into symmetric matrices. It preserves distances inside every ranked chamber; on the chosen apartment it becomes a diagonal matrix. The Euclidean chord therefore supplies a lower bound against **all paths in the full space**, and interpolation attains it. The proof does not assume that a minimizing path remains inside the apartment, or use a CAT(0) theorem as an unproved premise.

## Deliverables

- [Paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Fast common-support implementation](checks/apartment.py), [independent checks](checks/verify.py), and [recorded results](checks/results.json).
- [General flag-chord implementation](checks/flag_chord.py), [independent flag/partition checks](checks/verify_flags.py), and [recorded flag results](checks/flags_results.json).
- [Source and novelty audit](SOURCE_AUDIT.md), [paper/Lean map](PROOF_MAP.md), and [review record](REVIEW.md).
- [Lean project](lean/), [independent Challenge](lean/palomar/ApartmentGeodesics/Challenge.lean), [Solution replay](lean/palomar/ApartmentGeodesics/Solution.lean), and [submission instructions](SUBMISSION.md).
- [Deterministic Palomar archive](palomar-submission.zip), with a source manifest and archive hash.

## What is established

| Result | Scope |
|---|---|
| Canonical spectral lower bound | Every pair, independent of adapted basis and tied-event refinements |
| Complete attainment test | Exact distance and unique path on acceptance; explicit nonpartition-prefix obstruction and strict lower bound on rejection |
| Exact distance and path | Every common spanning-tree apartment, all taxon counts, rational or real nonnegative times |
| Recognition | A complete YES/NO test for this apartment class, including a maximum-score obstruction certificate |
| Caterpillar endpoint | Every caterpillar against every rooted time tree; the other endpoint need not be a caterpillar |
| Boundary cases | Multifurcations, tied times, zero internal edges and optional root-height bounds |
| Summary trees | A global nonexpansive retraction and a unique global Fréchet mean for any common-apartment sample |

The two balanced quartet topologies with pairs `01,23` and `02,13` do not share a spanning-tree apartment: the four forced edges form a cycle. The old recognizer has maximum score `9` below required score `10`. Nevertheless, when both trees have event times `(1,8,9)`, the generalized flag certificate succeeds and gives distance **`sqrt(128) = 8 sqrt(2)`**, with possible crossings `1/8, 1/2, 7/8`. This proves that the new method covers pairs excluded by the original class.

When both quartet time vectors are `(1,2,9)`, the same spectral lower bound is not attained: the middle of the chord exposes a one-dimensional subspace containing no taxon-pair difference. The certificate proves a strictly larger true distance, but does not compute that remaining distance.

The paper example has exact distance `sqrt(59)` and chamber parameters `1/3, 2/5, 1/2`.

## Verification and formal boundary

The exact checks compare recognition against independent spanning-tree enumeration. They test caterpillar supports, rational spectral chambers, apartment coordinates, affine paths and boundary cases.

The flag tests compare ranked-pair prefixes with independently enumerated set partitions and reconstruct spectral path points. They check basis changes, tied refinements, quartet inequalities and a counterexample to general diagonal retraction.

**AI reviewed and Lean verified.** The pinned Lake build passes. The transitive axiom audit of the library and Solution found no dependencies outside `propext`, `Classical.choice` and `Quot.sound`. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

Lean proves the finite matrix identities, tied-block calculation, polygonal calibration, affine-path length, collision bound, graph support and connectedness statements, caterpillar parent construction, weighted variance and global minimum transfer. The linear algebra covers coordinate-span intersections, affine downsets and the partition-flat rank criterion via a collapse map and rank-nullity. The paper supplies simultaneous-basis existence, refinement invariance, partition projectors, recovery of the quotient tree and the intrinsic metric and minimizing-path arguments. [PROOF_MAP.md](PROOF_MAP.md) relates these results to the geodesic theorem.

## Reproduce

```sh
python3 checks/verify.py
python3 checks/verify_flags.py
python3 lean/scripts/sync_formal.py --check
python3 checks/make_submission.py --check
```

## Local Lean verification

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/ApartmentGeodesics/comparator.json
```

The project pins Lean and Mathlib to `v4.37.0-rc1`.

## Prior work and remaining problem

The tree-support criterion, simultaneous flag bases and building-apartment background are credited to the literature. The proposed contribution is the exact Euclidean `t`-space application: global calibration, a canonical bound with a complete polynomial attainment test, path output and the faster caterpillar-endpoint class. Existing repository work on discrete/`L1` time-tree distances is excluded from the novelty claim.

For pairs rejected by the generalized spectral certificate, the package does not determine an exact geodesic, a general polynomial-time algorithm, or hardness. Diagonal projection in an arbitrary adapted basis can leave the valid tree image, so the graph-apartment retraction and global-mean theorem are not extended automatically to the larger class.

Research directed by The-Anh Vu-Le. Distributed under Apache-2.0.
