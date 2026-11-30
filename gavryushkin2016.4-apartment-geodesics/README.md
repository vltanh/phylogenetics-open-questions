# Exact Euclidean geodesics from common spanning-tree apartments

**Question:** `gavryushkin2016.4`, Problem 16 of Gavryushkin–Drummond (2016).  
**Result status: Partial.** The general Euclidean `t`-space problem remains open here.

This package gives an exact polynomial-time method for every pair of time trees whose clades share a supporting spanning tree on the taxa. **Every pair with one caterpillar endpoint belongs to this class**, for arbitrary numbers of taxa. The same method computes global Fréchet means of samples with common support.

Given a supporting graph tree `G`, assign to each edge `{u,v}` the time of `MRCA(u,v)` in each input. The `t`-space distance is exactly the Euclidean distance between these vectors. Interpolating the vectors and reconstructing by connected components gives the full globally shortest path. A maximum-weight spanning-tree calculation recognizes the class in `O(m n²)` elementary operations for `m` inputs on `n` taxa. Compact pair paths have `O(n)` entries; explicit chamber changes have at most `binomial(n−1,2)` isolated events.

The proof constructs a global spectral map into symmetric matrices. It preserves distances inside every ranked chamber; on the chosen apartment it becomes a diagonal matrix. The Euclidean chord therefore supplies a lower bound against **all paths in the full space**, and interpolation attains it. The proof does not assume that a minimizing path remains inside the apartment, or use a CAT(0) theorem as an unproved premise.

## Deliverables

- [Paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Exact implementation](checks/apartment.py), [independent checks](checks/verify.py), and [recorded results](checks/results.json).
- [Source and novelty audit](SOURCE_AUDIT.md), [paper/Lean map](PROOF_MAP.md), and [review record](REVIEW.md).
- [Lean project](lean/), [independent Challenge](lean/palomar/ApartmentGeodesics/Challenge.lean), [Solution replay](lean/palomar/ApartmentGeodesics/Solution.lean), and [submission instructions](SUBMISSION.md).
- [Deterministic Palomar archive](palomar-submission.zip), with a source manifest and archive hash.

## What is established

| Result | Scope |
|---|---|
| Exact distance and path | Every common spanning-tree apartment, all taxon counts, rational or real nonnegative times |
| Recognition | A complete YES/NO test for this apartment class, including a maximum-score obstruction certificate |
| Caterpillar endpoint | Every caterpillar against every rooted time tree; the other endpoint need not be a caterpillar |
| Boundary cases | Multifurcations, tied times, zero internal edges and optional root-height bounds |
| Summary trees | A global nonexpansive retraction and a unique global Fréchet mean for any common-apartment sample |

The two balanced quartet topologies with pairs `01,23` and `02,13` do not share such an apartment: the four forced edges form a cycle. The recognizer has maximum score `9` below required score `10`. This excludes the method's class, not other possible algorithms for that pair.

The paper example has exact distance `sqrt(59)` and chamber parameters `1/3, 2/5, 1/2`.

## Verification and formal boundary

The exact checks passed for 385 recognition comparisons against independent spanning-tree enumeration, 12,980 caterpillar supports, 250 rational spectral chamber comparisons, 100 spectral apartment points, 140 rational affine-path fixtures, and three boundary/rejection cases. Every arithmetic check uses rational numbers; none treats a numerical optimizer as an exact certificate.

The Lean package has 51 synchronized targets. Its canonical proofs and independent Solution contain no `sorry`, `admit`, or new axiom declarations. The Challenge intentionally replaces proofs by target holes. **Lean has not been compiled, elaborated or kernel-checked.** The source audit and statement comparison are not a substitute for those checks.

The formal draft proves the finite matrix identities, tied-block calculation, polygonal calibration, affine-path length, collision bound, actual graph support/connectedness statements, caterpillar parent construction, weighted variance and global minimum transfer. The paper supplies the construction of partition-subspace projectors, recovery of the quotient time tree from their spectral map, and the identification of the intrinsic metric. These foundational geometric steps are not advertised as a completed concrete Lean formalization of all `t`-space. [PROOF_MAP.md](PROOF_MAP.md) identifies this boundary for each result.

## Reproduce

```sh
python3 checks/verify.py
python3 lean/scripts/sync_formal.py --check
python3 checks/make_submission.py --check
```

The following verification gates are prepared but were **not run**:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/ApartmentGeodesics/comparator.json
```

The dependency versions match the Fischer reference layout: Lean and Mathlib `v4.37.0-rc1`, with a copied and project-renamed lock manifest. No external Palomar submission is claimed.

## Prior work and remaining problem

The tree-support criterion and spanning-tree apartment background are credited to the literature. The new claim is their exact Euclidean `t`-space application, with explicit global calibration, recognition, path output and caterpillar-endpoint coverage. Existing repository work on discrete/`L1` time-tree distances is excluded from the novelty claim.

For pairs rejected by common-apartment recognition, the package does not determine an exact general geodesic, a polynomial-time algorithm, or hardness. Extending the method beyond this class is the main remaining problem.

The-Anh Vu-Le directed the work. OpenAI Codex prepared the mathematics, implementation, proof draft and packaging; other agents reviewed the mathematics and sources. No person has checked the proof line by line. License: Apache-2.0, inherited from the repository.
