# Verification record

Date: **November 29, 2026 (America/Chicago)**. Source-reviewed, uncompiled draft. No Lean compiler or elaborator was invoked.

## Exact rational checks — passed

`python checks/verify.py` uses Python standard-library `Fraction` arithmetic. It compares the algorithm against independently constructed all-pairs MRCA matrices and constructs spectral projectors from incidence bases using exact Gaussian elimination.

| Check | Cases |
|---|---:|
| Matrix projection, ultrametric and fixed-point identities | 26,820 |
| Cutoff partition equivalences | 155,888 |
| Composition with coordinatewise maximum dates | 26,820 |
| Independent spectral diagonal and Pythagorean certificates | 240 |
| Joint internal-event/date injective selections and contraction | 600 |
| Leaf-ray distance identities | 2,980 |
| Zero-height, tied-date and worked-example fixtures | 8 |

Coverage: every labelled binary topology through five labels, with a full three-value date grid, for the projection/semigroup checks; exact spectral certificates on independent feasible trees through seven labels; generic combined event orders and rational perturbations through seven labels; every topology through five labels for the ray identity; zero-height boundary fixtures through eight labels. The demo's nearest point changes topology and has exact distance five.

Finite checks support implementation and catch counterexamples; they do not establish the unrestricted theorem.

## Mathematical and source review

The coordinating agent independently derived and checked the fixed-date projection, joint event selection, Pythagorean remainder, leaf-ray identity, concavity, and product convexity. A separate geodesic agent reviewed the full manuscript and all five canonical Lean files. It checked the sensitive Mathlib APIs and identified two source corrections: `integral_mono` takes a pointwise comparison, and `sum_image` can receive the embedding's `InjOn` proof directly. Both were applied. It also requested explicit nonnegative mean weights, now stated.

The coordinating agent subsequently reread the complete manuscript and canonical sources and independently reran the entire exact-check script; all counts above passed again. No additional mathematical issue was found in that review.

The paper specifies the doubled contribution of moving ancestral date/attachment coordinates, the zero-edge completion, the fixed external time origin, the unbounded-ray justification and height caps, and the distinction between fixed-fiber projection and projection onto the variable-date space.

## Package checks — passed

- 32 complete theorem interfaces and definitions synchronized literally across the canonical library, independent Challenge and independent Solution.
- Solution imports only Mathlib and replays the full canonical proof text.
- Canonical modules and Solution contain no intentional proof holes or custom axioms; Challenge contains its 32 intentional placeholders.
- Official v0.4 schema validation, dependency pin verification and byte-for-byte manifest/archive checks passed using `checks/package_check.py`.
- The seven-page paper was built with two pdfLaTeX passes. Every final rendered page was visually inspected; no overfull/underfull warnings, unresolved references, clipped text, missing symbols or layout defects were found.

## Pending

Lean parsing/elaboration, compilation, kernel checking, executable axiom/dependency audit, Comparator/NanoDa, human specialist review, exhaustive priority confirmation and external Palomar submission have **not** been completed. The formal geometric foundation boundary is in `THEOREMS.md`. No complete Lean implementation of the partition-chamber metric or the cited ambient CAT(0) theorem is claimed.
