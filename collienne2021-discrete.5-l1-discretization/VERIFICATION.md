# Verification record

## Mathematical and Lean source review

The responsible research agent, the coordinating agent, and an independent second agent reviewed the manuscript arguments and proof sources. The review covered the exact staircase conjugacy; finite-walk quantization and projection; the noncircular metric infimum proof; integer unit-path expansion; compact/unit minimum equivalence; centered rounding; explicit sharpness; and zero-face invariance. Pinned Mathlib signatures were checked for the finite Cauchy–Schwarz and square-sum inequalities, integer absolute-value casts, finite minima/maxima, and related APIs. Anonymous noncomputable sections are explicitly closed before the namespace ends.

This is **source review, not Lean compilation**. No Lean command, kernel replay, runtime `#print axioms` audit, Comparator, or NanoDa was run. The package does not claim machine verification or external acceptance. Supplied proof drafts contain no `sorry`, `admit`, or custom `axiom` outside the intentionally incomplete Challenge file.

## Independent executable checks

`python checks/verify.py` constructs finite glued weak-clock spaces without invoking FindPath. It enumerates binary ranked chambers, contracts zero internal edges to identify physical trees, and inserts only within-chamber coordinate-unit edges. BFS distances are compared against the direct zero-spacing evaluator.

| Taxa | Maximum weak clock | Physical vertices | Undirected edges | All endpoint pairs |
|---:|---:|---:|---:|---:|
| 2 | 4 | 5 | 4 | 15 |
| 3 | 4 | 35 | 60 | 630 |
| 4 | 3 | 154 | 402 | 11,935 |
| **Total** | | | | **12,580** |

Every returned trace is replayed. Each topology switch must have equal times and preserve the independently contracted physical tree. Final contracted trees and exact total lengths must match the targets and BFS answers.

Additional checks use 140 deterministic varied pairs across 2–8 taxa. They compare the exact slack identity with the independently retained discrete engine, test the corrected Nδ bound at δ=1, 1/3, and 10^−30, and independently reconstruct the chord certificate using complete clock vectors. There are 202 tied-face refinement comparisons, exact sharp translation and single-coordinate examples, and explicit near-extremal rounding cases approaching Nδ. The stored output is `checks/verification.json`.

Small-space BFS validates actual implementation behavior and physical face gluing; it is not presented as the general proof. The old discrete comparator is attributed and independent of the new zero-unit engine, while the BFS construction is independent of both implementations.

## Package checks

`python lean/scripts/sync_submission.py --check` verifies all definitions, all theorem signatures, topological import order, complete standalone proof replay, namespace/section nesting, and absence of holes/custom axioms in canonical sources and Solution. Challenge has exactly one intentional placeholder per exported theorem. Current total: **11 canonical modules, 125 theorem targets**.

`python checks/verify_metadata.py` validates `formalization.yaml` against the bundled official v0.4 JSON schema, copied from the reference package. The schema source is recorded in that script.

`python checks/build_submission.py --check` checks every archived source hash, exact membership, manifest, and the outer archive SHA-256. The archive is deterministic for a fixed file set. Source and generated text files end with exactly one newline.

The manuscript is compiled with pdfLaTeX and its rendered pages inspected for layout. Compiling the paper does not compile Lean. Temporary LaTeX products and rendering images are excluded from the submission.

## Remaining verification work

Lean elaboration, dependency resolution, kernel verification, actual axiom inspection, Comparator/NanoDa execution, and Palomar submission remain for a machine-enabled follow-up. A later Lean run may expose proof-script or API issues despite the source review. The mathematical boundary is the explicit published source theorem and model identifications documented in `THEOREM_MAP.md`; no unproved new metric-limit assumption is imported.
