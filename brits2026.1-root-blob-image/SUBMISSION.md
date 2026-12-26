# Palomar handoff

**Catalogue status: Partial. Formal status: complete source-reviewed, uncompiled drafts.**

- Repository: `vltanh/phylogenetics-open-questions`.
- Project: `brits2026.1-root-blob-image/lean`.
- Challenge: `palomar/RootBlobImage/Challenge.lean`.
- Supplied Solution: `palomar/RootBlobImage/Solution.lean`.
- Comparator: `palomar/RootBlobImage/comparator.json`.
- Registry metadata: `palomar/RootBlobImage/formalization.yaml`.
- Paper: `docs/paper.pdf`, editable `docs/paper.tex`.
- Full dependencies: `lean/lake-manifest.json`.
- Lean: `v4.37.0-rc1`; Mathlib:
  `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

The Challenge imports only Mathlib and contains independent canonical definitions
and intentional target holes. The Solution supplies complete matching source
proofs. The comparator permits only `propext`, `Classical.choice`, and `Quot.sound`.
`lean/scripts/Audit.lean` enforces that transitive allowlist when eventually run;
the source scan does not claim to perform a transitive axiom audit.

`checks/package.py` checks the canonical definitions and headers, scans proof
sources, runs the exact computations, validates metadata against the bundled
standalone official v0.4 schema, and produces `SHA256SUMS`, `submission.zip`, and
`submission.zip.sha256`. It byte-checks the archive against the final directory.
Archive order and timestamps are fixed for reproducibility.

The paper's exact parameter spaces and coverage are part of the handoff.
Standard Fourier inversion and the cited exponential-rate dictionary are model
background, not claimed formal proofs of matrix exponentials. See
`docs/COVERAGE.md` and `VERIFICATION.md`.

Use the immutable head commit from the PR and the archive checksum when submitting.
Lean elaboration, kernel replay, the transitive axiom audit, Comparator and NanoDa
remain to be run. This task prepared the package; it did not submit it to Palomar.
