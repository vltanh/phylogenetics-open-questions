# Validation and formal scope

Status: **Claimed** mathematics; **source-reviewed, uncompiled** Lean draft.

## Performed

- Independent mathematical review of the branch gaps, equality recursion, centre moves, strictly decreasing heavy-branch descent, and global equality accounting.
- Independent homogeneous quartic certificate and symbolic verification of its two principal polynomial identities.
- Source review against the pinned Mathlib APIs for list sums, relation closures, natural-power injectivity, and ordinary density limits.
- Exact standard-library enumeration of 679 rooted ternary shapes with 2–9 leaves. The recurrences were checked against literal leaf restriction, independently built unrooted graphs, and the centre algorithm. Saved results: `checks/route_checks.json`.
- Source synchronization of shared theorem-free definitions and all 19 target signatures; no proof-module import in Challenge.
- A comment-aware source scan excludes `sorry`, `admit`, `axiom`, `native_decide` and `unsafe` from library and Solution. Challenge's 19 intentional holes are counted separately.
- Metadata validation against the official `formalization.yaml` v0.4 schema, with a local schema snapshot for reproduction.
- PDF generation and visual inspection of all five pages; no remaining overfull boxes, missing references, or unexpected source control characters.
- Deterministic archive construction and exact payload, SHA-256 and CRC checks; the archive is reproducible from the included builder.

## Not performed

Lean elaboration or compilation, kernel checking, execution of `#print axioms`, Comparator, NanoDa, external Palomar submission, registry acceptance, and independent human peer review have not been performed. Source-level validation is not a substitute for these checks. No compilation was requested for this draft.

## Model fidelity

The Lean `Tree` type directly encodes finite rooted trees with two or three children at every internal vertex. `stars` and `copies` count primitive disjoint leaf allocations, not an assumed extremal recurrence. Section 2 of the paper proves their bijective interpretation as induced leaf-subset counts in prose. Actual tree-valued centre moves, their count invariance, and terminating centroid descent are formal proof targets. The equality endpoint is literal reachability of four identical complete branches.

The ordinary graph-isomorphism interpretation and an independent graph-based definition of leaf restriction are not separately formalized. The Python checker uses both representations as independent finite checks. The greatest-limit target uses ordinary density with denominator `N(N-1)(N-2)(N-3)/24`, and supplies a valid growing family attaining the constant.

## Remaining review risks

The mathematical argument and source scripts are reviewable but uncompiled. Tactic elaboration, implicit arguments, coercions and pinned API details may require repair before a kernel-checked submission. Any repair must preserve exact Challenge signatures, the theorem-free shared definitions, and the manuscript theorem map. The source checks deliberately do not describe such pending work as completed verification.
