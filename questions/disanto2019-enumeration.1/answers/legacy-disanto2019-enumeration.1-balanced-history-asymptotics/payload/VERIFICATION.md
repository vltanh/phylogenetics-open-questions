# Verification record

**Complete growth claim; Verified finite artifact.** The fresh pinned build, target audits and both Comparator kernels passed all 13 targets. The enforcing whole-library audit covers 306 declarations with only standard dependencies. The combined question remains Partial because its generating-method extension is unresolved; this artifact Advances that question while the complete growth theorem remains Claimed.

## Mathematical and source review

The authoring agent derived the actual-map constructions, finite sandwich and asymptotic constant. The coordinating agent independently reviewed the model, both injections, the hook recurrence and shifted power-sum bound, all zero-height cases, and the explicit normalized-logarithm error bound. It checked that reverse depth determines the image edge only along the particular event's ancestor path. No mathematical gap was identified.

The source review checked the geometric-sum identity in the exact pinned Mathlib source, dependent tree indices and induction parameters, finite-cardinality arguments, cancellation-free natural-number statements, and boundary conventions. An explicit sum-congruence factorization replaced a potentially fragile normalization in the hook upper proof. The subsequent Lean run checked these arguments in the pinned environment.

Generic tree/history definitions and the hook lower-bound foundation are adapted with attribution from repository PR #319. New files prove the depth geometry, both full-tree encodings, cut bound, hook upper bound and finite sandwich. The Challenge imports only definitions; its 13 proof holes are intentional. The implementation and Solution contain no intentional `sorry`, `admit`, new `axiom`, `unsafe` or `native_decide`. The bundled axiom audit passed for all 13 library targets and all 306 library/Solution declarations.

The environment is pinned to Lean `v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

## Executed independent checks

| Exact check | Coverage |
|---|---:|
| Candidate actual edge maps at heights 0–3 | 330 |
| Valid actual histories | 175 |
| Distinct reverse-depth encodings | 175 |
| Literal histories constructed from forest heaps | 117 |
| Two-sided hook inequalities | 104 |
| Heap-cut inequalities | 66 |
| Full finite history sandwiches | 66 |
| Shifted power-sum inequalities | 910 |

Actual edge-map enumeration is independent of the extended-history recurrence. It finds `1,1,4,169` histories at heights zero through three. Every map from the lower injection is separately checked for ancestor admissibility, ancestry preservation and uniqueness. Integer tests cover heights through ten for the full sandwich and heap cut; they include zero-height cases and all cut positions. These checks corroborate the universal proof, rather than establishing it by finite testing.

The large-height table uses a floating log-space implementation of the established recurrence. Those values are explicitly illustrative and are not interval certificates. No empirical fit supplies the theorem or constant.

## Formalization boundary

All numbered finite theorem and lemma components are listed in `THEOREM_MAP.md` and matched to 13 Challenge/Solution targets. Standard paper-level logarithm inequalities, the geometric series tail, asymptotic limits and generating-function radius deductions are explicit but not separately formalized in Lean. The finite sandwich is stronger than a bare limit claim and supplies the universal inequalities from which these consequences follow.

Package checks validate the official v0.4 metadata schema, exact target signatures, proof-admission boundary, pinned project, manifest, archive membership and archive bytes. These checks do not execute Lean. The package is prepared for handoff; both independent kernel acceptances are recorded in `checks/kernel-verification.json` and the raw Comparator log. No external Palomar registry acceptance is claimed.

The revised manuscript was rebuilt from the updated LaTeX source. The source archive and SHA-256 manifests were regenerated and validated.

## Original source and interface fidelity

[The full source review](docs/AUDIT.md) separates the solved growth component
from the genuinely separate generating-method component on printed page 185.
A sharper raw-count asymptotic and a useful normalized generating function are
not imposed as extra requirements. All 46 original public library headers and
13 target statements are preserved; `checks/source_audit.py` checks their
recorded interfaces and exact source hashes. No mathematical proof source was
changed by this review. The expanded whole-library audit and fresh both-kernel
replay are recorded in `checks/runtime/`.
