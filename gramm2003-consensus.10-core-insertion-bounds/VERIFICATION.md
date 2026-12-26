# Verification record

## Completed

- The mathematical decomposition was reviewed: chosen supports contain at most one outside label, so outside groups are disjoint, and independent edge choices are simultaneously realizable.
- The update proof was reviewed: each changed quartet row belongs to n−4 quintets; its own-center messages exclude that row; each neighboring center is a unique remove-one/add-one replacement.
- Independent enumeration uses rooted binary trees with an anchor removed and edge-cluster quartet splits. The implementation uses unrooted edge insertion and graph-distance quartet splits.
- Exact rational checks passed: 1,068 tree profiles; 855 conditional exactness comparisons; 80 arbitrary-core optima and 80 attaining graph checks; 40 incremental row changes; 33 safe exclusions over four budgeted cases.
- Weighted witnesses and the complete six-taxon strict-improvement certificate are recorded in `checks/verification-results.json`.
- All 47 source interfaces have identical theorem types and two copied pure-definition blocks, including explicit placement, unique-leaf validity and additive actual-restriction attainment. The independent Challenge imports only Mathlib. Only its intentional statement holes contain `sorry`.

- The five-page PDF was built twice with pdfLaTeX, checked for unresolved references and overflows, and all pages were visually inspected.
- Metadata passed the official v0.4 JSON schema; all dependency commits are pinned.

## Pending

Lean elaboration/compilation, kernel verification, actual transitive axiom audits, Comparator and NanoDa execution, independent human specialist review, and external Palomar submission.

The proof-library sources are complete draft scripts with no deliberate admissions or custom axioms. Static review cannot establish that the Lean kernel accepts them. `CORRESPONDENCE.md` records the remaining interpretation and implementation boundaries; the manuscript does not claim that all graph-level semantics or all operation counts are mechanized.
