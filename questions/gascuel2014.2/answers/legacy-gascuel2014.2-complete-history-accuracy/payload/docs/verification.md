# Verification record

Reporting date: **29 November 2026, America/Chicago**.

## Exact computation checks

`python3 checks/verify.py` passed:

- 1,280 exact rational comparisons of matrix powering against the scalar recurrence, for 160 leaf counts and eight parameter values.
- Four polynomial identities checked by exact coefficient arithmetic: the characteristic polynomial at `1`, `1−p`, `1−5p²`, and `1−5p²+16p³`.
- 200 exact endpoint checks, including `p=0` and `p=1/2`.
- Three rejected invalid inputs.

`python3 checks/independent_review.py --compact` passed:

- All 48 unordered rooted binary tree shapes with one through eight leaves.
- 857,898 complete vertex assignments, enumerating both root states and every internal state.
- Seven exact rational edge probabilities: `0`, `1/100`, `1/20`, `1/10`, `1/5`, `1/3`, `1/2`.
- 336 comparisons of the actual sum of per-observation maximum joint masses against the proposed recurrence.
- 25,690 positive-mass tied observations handled without multiplying the maximum by tie count.
- Root-conditioned probability normalization checked for every finite enumerated model.

The independent oracle does **not** calculate Fitch sets or parsimony scores. It groups literal vertex assignments by their observed leaves and maximizes their actual joint masses. Its separate 90-digit closed-form/recurrence checks (392 cases) and critical-window diagnostics through `n=10^12` are numerical diagnostics, not proofs of limits.

## Mathematical and source review

The research agent developed the explicit assignment-to-score bridge and exact law. A separate agent authored the literal-history enumerator and the finite/limiting scalar proof modules. The coordinating agent independently reviewed the model, probability objective, classical enumeration, exact recurrence, root bounds, logarithm estimates, limits, tree-sequence wrappers, and randomized edge extension. A further independent agent reviewed the core modules and confirmed the root expansion `R=1−5p²+16p³−64p⁴+O(p⁵)` symbolically. No mathematical blocker was found in the stated model.

The detailed coordinating review is [INDEPENDENT_REVIEW.md](INDEPENDENT_REVIEW.md). These are AI-agent reviews, not human peer review.

## Formal-source and package checks

`python3 lean/scripts/sync_targets.py --check` passes **43** target-header comparisons, the independent shared-definition comparison, and the static scan for proof admissions/new axioms outside the Challenge. The Challenge imports Mathlib only; the Solution imports the canonical proof library.

`python3 checks/verify_package.py` passes the official **formalization.yaml v0.4** JSON schema, target alignment, comparator configuration, required package paths, manuscript presence, and reference dependency pins. The metadata file uses JSON-form YAML.

`python3 checks/build_submission.py --check` verifies exact archive membership, bytes, and SHA-256 values against all deliverable source files. Archive generation uses deterministic timestamps and sorted paths. Generated TeX logs and Python caches are excluded.

## PDF

The coordinating agent ran two final `pdflatex` passes, with no unresolved references, overfull boxes, or remaining warnings reported. All **six pages** were rendered with Poppler and visually inspected. No clipping, overlap, missing mathematical symbols, or layout blocker was found. The final inspected PDF is **348,370 bytes**.

## Deliberately not run

At the user's instruction, no Lean compiler, `lake build`, Lean axiom printer, Palomar Comparator, or NanoDa checker was invoked. Static checks do not establish elaboration or kernel validity and may miss source errors. The manuscript and metadata consistently call the proof an **uncompiled, source-reviewed draft**. No external Palomar submission or acceptance occurred.
