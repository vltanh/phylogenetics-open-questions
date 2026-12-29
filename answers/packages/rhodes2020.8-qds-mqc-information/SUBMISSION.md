# Palomar submission source package

- Project path: `rhodes2020.8-qds-mqc-information/lean`
- Independent challenge: `QDSInformation.Challenge`
- Solution: `QDSInformation.Solution`
- Configuration: `palomar/QDSInformation/comparator.json`
- Metadata: `palomar/QDSInformation/formalization.yaml`
- Manuscript: `docs/paper.pdf` and `docs/paper.tex`
- Pin: Lean and Mathlib `v4.37.0-rc1`, with the reference layout's pinned dependency manifest

The archive `submission.zip` contains this one-question directory's deliverables, source and checks. `MANIFEST.json` records SHA-256 hashes. It omits generated TeX build clutter and the archive itself.

## Source layout

Definitions are copied verbatim into the independent Challenge, which imports only Mathlib. The Solution imports the proof library and never imports the Challenge. Statement synchronization and independent exact Python checks pass. The proof source contains no admissions or additional axioms; intentional `sorry` placeholders occur only in Challenge targets.

## Local checks

```sh
python checks/verify.py
python checks/source_audit.py
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/QDSInformation/comparator.json
```

The verification record covers the graph checks, source synchronization, Lake build and axiom audit. Local Comparator accepted the Solution against the Challenge with Lean, NanoDa and verified Con-Ron.
