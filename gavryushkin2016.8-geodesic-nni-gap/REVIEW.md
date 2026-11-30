# Mathematical, source, and artifact review

Review date: 29 November 2026. Status: **Partial research result; source-reviewed uncompiled proof draft.**

## Mathematical checks

- The spectral feature is defined for every time tree, not only for a single caterpillar apartment. Telescoping at ties makes it independent of chamber refinement. Threshold eigenspaces recover partition blocks, giving injectivity. Its chamber isometry provides a global lower bound against paths leaving the apartment.
- Every simple event is a genuine topology change. The proof rules out a third equal coordinate, proves neighboring sorted ranks, identifies the local move `((A,i),j)↔((A,j),i)`, and includes the bottom-cherry case A=leaf 0. The event count alone is not substituted for this bridge.
- Genericity fixes an arbitrary strictly increasing first endpoint. The complement is a finite union of proper linear hyperplanes in the second endpoint. Open/dense/full-measure assertions within an endpoint-order chamber are relative assertions. No unproved joint-genericity statement is made.
- The shortcut is a recursive derivation of literal binary-tree moves for arbitrary substituted subtrees. Every move preserves the full leaf multiset; distinct input labels ensure all intermediates are valid. The lower bound is an actual clade-difference invariant along any derivation. `reversalDistance` is the least actual move cost obtained by `Nat.find`, not an assumed number satisfying desired bounds.
- Distinct rational event times use uniqueness of sums of two distinct powers of 2. The unit-height normalization is common positive scaling. The theorem does not assert the upper bound 2n−5 is always the exact ordinary-NNI distance.
- For every common-support pair, common clades persist by affine internal-edge/boundary-edge inequalities. The common hierarchy partitions G edges into groups of size k_v−1. Different groups cannot yield a genuine NNI: an internal edge at height t forces every separating clade-boundary edge above t, isolating the active components. Consequently K≤Σ choose(k_v−1,2)≤choose(r+1,2), where r=Σ(k_v−2)≤D. Same topologies have r=K=0 but may still have rank-only changes. Common-prefix blocks give the star specialization, with an actual `Equiv.Perm` cut lemma in source.
- The merge-sort event reporter has output-sensitive operation count and shared output storage. Full tree output has separate costs. Nonsimple events remain grouped; they are not silently replaced by binary transitions.

An independent coordinating agent reviewed the paper's core arguments and the actual Trees/Crossings/Family source, including the added collision/adjacency bridge and the common-support extension. A second independent research agent checked the Crossings/Family APIs and proofs, and an independent audit agent checked the block-bound and common-support arguments. The geodesic agent independently reviewed all five Separation targets and the extended supporting-tree proof. No concrete mathematical error remained after review. Final kernel verification is not claimed.

## Exact formal boundary

There are 75 public theorem targets. `checks/statement-map.json` maps them to all seven numbered paper statements. Canonical modules and the independent Solution contain complete source scripts without `sorry`, `admit`, or custom axioms. The Challenge imports only Mathlib and has exactly 75 deliberate target holes. Source synchronization checks exact replay and every target signature; the Solution does not import the Challenge or a canonical module.

The source covers:

| Paper | Lean content |
|---|---|
| Lemma 1 | Rank-one Frobenius algebra, orthonormal feature norm, tied-block telescoping/refinement, flattening norm, finite-path lower bound |
| Theorem 2 | Affine segment length/telescoping and calibration against arbitrary chart chains; the concrete flag-map instantiation is in the paper |
| Theorem 3 | Exact inversion/root correspondence, isolated-collision neighborhood, consecutive ranks, order reversal, literal adjacent comb NNI, proper coincidence forms and Haar open/full-measure genericity |
| Lemma 4 | Actual raw-tree moves, exact shortcut derivation, full leaf-multiset preservation, clade-difference lower bound, and least-cost interval |
| Theorem 5 | Reversal inversion count, actual-distance ratio bounds, strict nonoptimality for n≥5 |
| Theorem 6 | Actual permutation common-cut separation, block-pair bound, defect identity, r=0 case and positive-r ratio; affine clade separation and active-path isolation on explicit edge endpoints |
| Theorem 7 | Power separation, explicit positive/oppositely ordered coordinates, unit-cap bounds, unique crossings, common scaling, exact event count |

The concrete polyhedral quotient construction of t-space, construction/recovery of partition subspaces and orthogonal flags, supporting-tree construction and hierarchy-group cardinality, and the active-component realization of the local NNI pattern remain mathematical proofs in the manuscript. We do not represent them as fully instantiated Lean definitions of t-space or a verified geometry library. Constructing all common-hierarchy edge groups (or common-prefix blocks in the star case), identifying their defect r with the actual clade difference, and deriving the concrete genuine-event count K≤blockPairs, are paper-level combinatorial instantiations. The ratio target receives these hK and hD bounds; it does not itself construct or count the permutation blocks. The actual permutation common-cut separation and full block arithmetic are source targets. The metric uniqueness consequence and runtime accounting likewise are paper proofs, not extracted Lean runtime guarantees.

Source API inspection used the pinned Mathlib v4.37.0-rc1 source for finite Haar-null submodules, open/full-measure density, finite-filter eventual quantification, real-power order, finite-cardinality and distance-chain APIs. Noncomputable sections are explicit. No Lean compiler, elaborator, kernel, cache/build, axiom audit, Comparator or NanoDa execution was performed. The permitted standard axioms in the comparator are a proposed policy; actual dependencies are not measured by a run.

## Exact executable checks

`checks/verify.py` compares the implemented event list against quadratic inversion enumeration, checks exact rational equalities, checks each tree transition via independently computed clades, checks literal NNI neighborhoods on bounded instances, and uses BFS for small actual graph distances. It also validates replay, target maps, schema and pins. The independent general-support checker directly reconstructs forest mergers and checks all common clades, active-component incidences, hierarchy-group sizes and event types on 700 pairs; it imports no apartment code. These checks exercise different representations; they are not a proof of general shortestness.

All eight pages of the final PDF were rendered and visually inspected. The final TeX pass has no overfull/underfull boxes, unresolved references, or layout warnings. The final source pass validates the metadata and deterministic archive/manifest reproduction. A prepared Palomar bundle is not an external submission.
