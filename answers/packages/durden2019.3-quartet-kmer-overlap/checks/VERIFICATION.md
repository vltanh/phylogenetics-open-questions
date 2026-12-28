# Verification record

Date: 2026-11-29. Revision: uniform theorem for every fixed finite k≥2.

## Completed

- Read the original Durden–Sullivant model and question (arXiv:1705.06993;
  DOI 10.1007/s11538-018-0399-1), including its arbitrary unrooted branch
  lengths and the expected-distance formula.
- Targeted searches for the precise four-taxon/k-mer question found no direct
  later resolution. This is not an exhaustive publication-priority audit.
- Checked the related Fan–Legried–Roch 2022 impossibility result and cited its
  distinct two-state, whole-sequence-count, long-sequence consistency scope.
- Two-agent mathematical and source review of the uniform low-coefficient
  derivative, opposite-pair quotient geometry, actual strict chart derivatives,
  small-fidelity ordering, and inverse-function overlap argument.
- Exact symbolic all-k coefficient identities, quotient maps and determinant
  factors, inverse resolving-edge coordinate, and normalized-row formula.
- Diagnostic exact k=2,...,9 checks, explicitly not used to infer the universal
  result. The proof for all k is the positive-derivative argument.
- Independent exact reconstruction of both original k=2 6-by-6 Jacobians;
  four left/right inverse identities, determinant values, and inward directions.
- Mathlib API source review at the pinned revision. This review corrected
  inherited constant-derivative argument order and made derivative conversion
  tactics insensitive to whether definitional equalities close automatically.
- Source scan excluding deliberate Challenge goals found no `sorry`, `admit`,
  or custom `axiom` declarations in the proof library or Solution.
- All 16 Challenge/Solution declaration headers and configured target names
  compared exactly. Challenge imports only theorem-free canonical definitions.
- Palomar v0.4 metadata validated against the official JSON schema.
- Six-page manuscript compiled with pdfLaTeX; every page rendered and visually
  checked. No overfull boxes or unresolved references remain.

- The pinned Lake build passed. The elaborated axiom audit checked 404
  project declarations using only the three standard permitted axioms.
- Palomar Comparator accepted all 16 theorem targets in Lean and NanoDa.
  Both modules import the shared concrete model definitions.

External review, publication-priority certification, and submission remain pending.

## Reproduce

From the question directory:

```bash
python checks/verify.py
python checks/verify_all_k.py
```

The first verifies the retained exact k=2 certificate and scans all proof
sources. The second verifies symbolic all-k identities, finite diagnostics,
and all 16 matching target headers. Neither invokes Lean.

## Pins and boundary

- Lean: `v4.37.0-rc1`.
- Mathlib: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

The formalization concerns every fixed finite k≥2, with unknown population and
non-ultrametric branch lengths, and positive finite parameters in the open
overlap. Full sequence laws, observations at multiple k simultaneously, and
clock restrictions are outside its scope. The published coalescent expectation
formula remains an explicit external model interface.
