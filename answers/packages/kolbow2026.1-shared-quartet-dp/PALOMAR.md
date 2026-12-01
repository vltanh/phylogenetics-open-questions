# Palomar handoff

Prepared submission draft; no external submission has been made.

- Project directory: `lean` in the isolated source snapshot prepared for this package.
- Metadata: `lean/formalization.yaml`.
- Challenge: `lean/palomar/SharedQuartet/Challenge.lean`.
- Solution: `lean/palomar/SharedQuartet/Solution.lean`.
- Comparator: `lean/palomar/SharedQuartet/comparator.json`.
- Lean: `leanprover/lean4:v4.37.0-rc1`.
- Mathlib: commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

The Challenge imports only Mathlib and includes the canonical definitions independently. The 19 Solution statements are literal matches and prove the same finite recurrence claims from the library. The paper's NMSC process interpretation and implementation cost model remain explicitly documented bridges.

After obtaining the pinned dependencies, reproduce the executed checks with:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lean scripts/FullAudit.lean
lake env lake comparator --config=palomar/SharedQuartet/comparator.json
lake env lean scripts/FullAudit.lean
lake env lake comparator --config=palomar/SharedQuartet/comparator.json
python3 scripts/check_sources.py
```

The pinned build, all 19 target axiom audits and the complete 286-declaration audit pass. Comparator accepts the exported solution with both Lean and NanoDa kernels. These checks do not assert external Palomar submission or acceptance. The challenge-only admissions are intentional; no library or Solution theorem is admitted. The review PR includes a `submission/` delivery wrapper with historical intake provenance, a refreshed verified source archive, and SHA-256 manifests. That wrapper is kept outside the archived source snapshot. The snapshot contains only this question’s source files, so unrelated historical Lean projects are excluded from its whole-repository scan.
