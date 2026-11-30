# Verification and cross-review record

**Priority boundary:** the original Steel–Matsen question is listed as solved in [Mike Steel's updated conjectures list](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/conjectures_updated.pdf), which credits Susko (2008). This package is a proposed explicit-form refinement with novelty unconfirmed. The current paper and `LITERATURE.md` govern the mathematical and attribution scope.

## Executed source audit

An independent packaging agent ran `checks/static_check.py` and confirmed:

- **21 complete target signatures** agree literally among Challenge, independent Solution and library, including let-bindings inside theorem statements.
- **16 definition declarations** have byte-identical source blocks in `Defs.lean`, Challenge and Solution.
- Challenge and Solution each import **only Mathlib**.
- All deliberate theorem holes are confined to Challenge. No proof placeholders, project axioms, opaque declarations or unsafe definitions were found in the library/Solution source scan.
- The metadata passes the bundled official `formalization.yaml` v0.4 schema.
- The toolchain and Mathlib SHA are consistent across Lake configuration and lockfile.
- Comparator selects exactly those targets/definitions, permits only the three specified standard axioms and requests NanoDa.

`static-results.json` contains the machine-readable result and the official schema's SHA-256. Static source comparison establishes written correspondence, not elaboration or kernel acceptance.

## Mathematical and implementation checks already recorded

The authoring agent's executed `checks/verify.py` report in `results.json` records:

- Five symbolic identities.
- 105 inverse/forward round trips; maximum error about `1.22e-13`.
- 105 finite-difference Jacobian comparisons; maximum relative discrepancy about `2.10e-5`.
- Seven independent half-line kernel-integral comparisons.
- Direct simplex quadrature totals about `1.00192` and `1.00056` on the reported grids. These are numerical approximations, not certified normalization bounds.
- Central density `2.59807621135`, mean coordinates approximately `1/3`, and posterior standard deviations approximately `0.2497708` under the stated equal-weight model.

The coordinating agent audited repository overlap and literature attribution. The author-maintained conjecture list marks the original question solved and credits Susko (2008); this correction is reflected in the paper, metadata and final shared screen. The coordinating agent and a separate question agent independently reviewed the concrete kernel, global inversion, Jacobian and likelihood-to-limit derivation; no concrete mathematical blocker was found. All six final PDF pages were visually inspected, with no clipping or broken layout. The final TeX build has no undefined references or overfull boxes.

## Limits

No Lean elaboration, compilation, kernel check, runtime axiom audit, Comparator or NanoDa run occurred. No human specialist review, external submission, author endorsement or exhaustive novelty certification is claimed.

The concrete half-line kernel, its analytic inverse and the stated Jacobian components have full draft proof scripts. The source-model CLT, likelihood localization, Laplace limit, inverse-function assembly, Gaussian pushforward and multivariate measure change remain outside the present mechanization. See `THEOREM_MAP.md`; the missing stochastic conclusion is not inserted as a project axiom.

The deterministic archive builder checks ZIP integrity and byte agreement for every payload file after manuscript and attribution edits. Checksums and a per-file manifest accompany the final archive; this packaging check does not execute Lean.
