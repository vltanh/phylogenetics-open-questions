# Mathematical and source review record

**Status: Claimed; source-reviewed and uncompiled.**

## Scope reviewed

The final manuscript has 15 numbered results and 45 aligned public Lean targets across 14 modules. The original seven book modules are retained, with explicit closing section delimiters added for standalone replay; their mathematical statements and proofs are unchanged. Seven global modules prove actual-walk clipping, conic model soundness/completeness, bounded compact attainment, global median and threshold equivalences, zero-column compression, and balanced-axis lower certificates.

The coordinating agent independently read the general manuscript Sections1–5 and all global mathematical modules, including GlobalDual.lean. It found no mathematical gap in the claimed reduction. It independently replayed the nonbook rational primal and dual files using the standard library, obtaining lower=upper=10 over eight compatible axis sets. Earlier coordinating review covered the book mathematics, atoms, normal orthant clipping, restricted domains, scalar-inner conventions, and the pinned Mathlib APIs.

## Source inspection and concrete issues addressed

- The intrinsic distance is defined as an infimum over actual finite compatible-orthant walks; a distance inequality is not hidden in a certificate field.
- Coordinate clipping maps path vertices and rejoins them, so no unproved assertion that a clipped affine trajectory remains affine is used.
- `ShortGeodesics` is exactly the cited classical support-completeness input, independent of median or conic claims.
- Epigraph coordinates have a rational upper cap, preserving compactness even when weights vanish.
- Empty/all-zero-weight samples use `zero_weights_origin`; the main nonempty-sample theorem does not silently cover an empty index type.
- Off-input coordinates are forced to zero, masks can be trimmed, and the norm identity for deleting zero columns is explicit.
- The exact polynomial threshold backend's local mask elimination is the statement of `segment_mask_iff`.
- The axis certificate uses finite compatible-support norm bounds, Cauchy–Schwarz on each genuine segment, telescoping, and an infimum argument that handles zero weights separately.
- `IsMinOn` takes an explicit point argument in the pinned source; the minimum extraction uses `hmin s' membership`.
- Mathlib31ce06eaadf4a200c0e1407c5f10953cf606b8f8 source was inspected for `isCompact_iUnion`, `isCompact_univ_pi`, `IsCompact.exists_isMinOn`, `Finset.sum_mul_sq_le_sq_mul_sq`, `Fin.sum_univ_succ`, `Fin.sum_univ_castSucc`, `Fintype.sum_subtype_add_sum_subtype`, and `le_of_sq_le_sq`.
- Every module and both independent Palomar files have balanced namespace/section nesting. Solution replays complete source modules; it does not alias library proofs against newly copied structures.

## Executed checks

`checks/verify_general.py` verifies the nonbook exact optimum10, rejects five altered certificates, checks degenerate and invalid inputs, verifies 300 exact clipping/cap instances, and checks strict/weak tripod thresholds using polynomial NRA. Its report is `checks/global-verification.json`. The nonbook NRA timeout is retained separately as an observed runtime limitation; it is not used as a certificate or repeatedly rerun.

The retained independent symbolic book checker was rerun successfully, including exact optima54/5 and295/4, atom thresholds, zero weights, and altered-dual rejection. The earlier numerical book verification report is retained; broad numerical benchmarks were not repeated without a new concrete risk.

Static audit checks exact Challenge/Solution replay, signature equality, complete target mapping, metadata schema, forbidden proof placeholders, pinned dependencies, whitespace, and namespace/section balance. The PDF is rebuilt from the final source and visually reviewed separately.

## Pending external validation

No Lean or Lake command was run. These drafts may still have elaboration or tactic issues despite source review. Kernel checking, an actual axiom audit, Palomar comparator execution, and external mathematical/novelty review remain necessary. The listed standard permitted axioms are expectations, not a completed kernel audit.
