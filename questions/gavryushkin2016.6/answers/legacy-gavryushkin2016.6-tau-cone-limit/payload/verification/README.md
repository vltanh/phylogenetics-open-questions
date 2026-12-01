# Verification record

Date: 2026-11-29. **Source-reviewed, uncompiled draft.** No Lean compiler or elaborator was invoked.

## Exact mathematics checks — passed

`python checks/verify.py` uses only Python's standard library and exact `Fraction` arithmetic. It independently constructs labelled partition histories and tests the weighted compatible-set cone criterion rather than just reevaluating the final bound.

| Check | Cases |
|---|---:|
| Fixed-pair survival/tail probabilities | 18 |
| Oriented root-size distributions | 14 |
| Partition-specific root-cut probabilities | 1,148 |
| Sharp one-large-block root-cut cases | 219 |
| Rational polynomial identities | 1,377 |
| Independent weighted cone tests | 32,733 |
| Four-event good history pairs | 9,120 |
| Pointwise failure certificates | 32,724 |
| Balanced-moment rate inequalities | 396 |
| Uniform-cube pointwise square certificates | 32,400 |
| Uniform-cube linear-rate inequalities | 9,995 |
| Independent finite-product signed variances | 27 |
| Exact squared-uniform moment calculation | 1 |

Coverage: all ranked histories through six taxa for the marginal formulas; all set partitions through seven taxa for the root-cut bound; every ordered pair of ranked histories through five taxa for weighted cone tests and pointwise domination; rational colour parameters and integer exponents for the contraction identity; `r=2,…,100` with four admissible `n` values for each rate check. The new cube tests also cover every integer `n=6,…,10000` for the linear-rate arithmetic, all five-taxon history pairs for the pointwise squared-mass certificate, and independent three-point product distributions for the generic variance identity. The unconditional three-taxon probability `2/3` is checked exactly. Full machine-readable counts are in `exact-checks.json`.

These finite checks do not establish the unrestricted theorem; the unrestricted argument is in the paper and the Lean source draft.

## Source and package checks — passed

- 35 target interfaces literally agree across canonical source, independent Challenge and independent full Solution replay.
- Shared definition blocks are copied identically, with only the namespace changed.
- Solution imports only Mathlib and replays all canonical proofs. It does not import Challenge or canonical theorems.
- No intentional proof holes or custom axiom declarations occur in canonical modules or Solution. Challenge contains exactly its 35 intentional placeholders.
- Metadata validates against the retrieved official `formalization.yaml` v0.4 schema, whose source URL appears in the schema itself.
- Lean toolchain and all Mathlib/transitive dependency commits are pinned using the reference layout's manifest.
- Seven-page paper built with two pdfLaTeX passes; all seven rendered pages were visually inspected. No TeX overfull/underfull boxes, unresolved references, clipping or missing symbols were observed.
- Payload manifest and deterministic ZIP checked byte-for-byte by `checks/package_check.py`.

## Independent agent review

The coordinating agent independently checked the root-subset count, root-cut contraction identity, first-pair hazard, four-event implication, absence of common nontrivial axes, moment-only extension and asymptotic arithmetic. It reviewed the principal Lean interfaces and identified several source-level improvements, which were applied: explicit denominator normalization, explicit positivity of `1−u`, matching `k≥2` in the numbered cherry lemma and Lean, and explicit treatment of shared positive axes. The manuscript's geometric crossing is at an interior point, not necessarily its parameter midpoint. In the follow-up review it independently checked the cube second-moment argument, exact `272/5` constant and principal Mathlib API usage, and requested the explicit removal of null all-zero normalization outcomes, which is now stated.

## Pending

Lean parsing/elaboration, compilation, kernel checking, executable axiom/dependency audit, Comparator, NanoDa, human specialist review, independent priority confirmation and external Palomar submission have **not** been completed. A source scan is not an axiom audit. The formal model boundary is documented precisely in `THEOREMS.md`; no end-to-end formalized stochastic genealogy or CAT(0) path metric is claimed.
