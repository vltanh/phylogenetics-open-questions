# Verification and cross-review record

The original Steel–Matsen question asks for the joint density. Steel's later SC1 entry marks its joint-or-marginal formulation solved and credits Susko (2008). See `LITERATURE.md` for the unverified overlap with Susko's results.

## Executed source audit

An independent packaging agent ran `checks/static_check.py` and confirmed:

- **21 complete target signatures** agree literally among Challenge, independent Solution and library, including let-bindings inside theorem statements.
- **16 definition declarations** have byte-identical source blocks in `Defs.lean`, Challenge and Solution.
- Challenge and Solution each import **only Mathlib**.
- All deliberate theorem holes are confined to Challenge. No proof placeholders, project axioms, opaque declarations or unsafe definitions were found in the library/Solution source scan.
- The metadata passes the bundled official `formalization.yaml` v0.4 schema.
- The toolchain and Mathlib SHA are consistent across Lake configuration and lockfile.
- Comparator selects the 21 theorem targets, permits the three specified standard axioms and requests NanoDa. The source audit checks the fixed definitions.

`static-results.json` contains the machine-readable result and the official schema's SHA-256.

## Mathematical and implementation checks already recorded

The numerical checks in `checks/verify.py` were rerun and reproduced the original values in `results.json`:

- Five symbolic identities.
- 105 inverse/forward round trips; maximum error about `1.22e-13`.
- 105 finite-difference Jacobian comparisons; maximum relative discrepancy about `2.10e-5`.
- Seven independent half-line kernel-integral comparisons.
- Direct simplex quadrature totals about `1.00192` and `1.00056` on the reported grids. These are numerical approximations, not certified normalization bounds.
- Central density `2.59807621135`, mean coordinates approximately `1/3`, and posterior standard deviations approximately `0.2497708` under the stated equal-weight model.

The review independently checked the CFN branch map, the score covariance, the likelihood localization and the inverse-Jacobian derivation.

## Lean verification

The pinned Lake build succeeded. All 21 targeted proofs passed the kernel and axiom audit using only `propext`, `Quot.sound` and `Classical.choice`. Integration verification on 1 December 2026 reran the shipped Comparator configuration and passed all 21 targets under both Lean and NanoDa. The whole-library audit checked 190 declarations and found only the three permitted standard dependencies. All 41 original public theorem signatures remain unchanged; the definitions file is byte-identical to the original PR.

## Remaining formal work

The concrete half-line kernel, its analytic inverse and the stated Jacobian components have checked Lean proofs. The source-model CLT, likelihood localization, Laplace limit, inverse-function assembly, Gaussian pushforward and multivariate measure change remain outside the present mechanization. See `THEOREM_MAP.md`; the missing stochastic conclusion is not inserted as a project axiom.

The archive builder checks ZIP integrity and the bytes of every payload file. Checksums and a per-file manifest accompany the archive.
