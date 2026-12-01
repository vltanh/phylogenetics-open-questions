# Palomar submission source package

- Project path: `rhodes2020.8-qds-mqc-information/lean`
- Independent challenge: `QDSInformation.Challenge`
- Solution: `QDSInformation.Solution`
- Configuration: `palomar/QDSInformation/comparator.json`
- Metadata: `palomar/QDSInformation/formalization.yaml`
- Manuscript: `docs/paper.pdf` and `docs/paper.tex`
- Targets: 37 exactly synchronized declarations
- Pin: Lean and Mathlib `v4.37.0-rc1`, with the reference layout's pinned dependency manifest

The archive `submission.zip` contains this one-question directory's deliverables, source and checks. `MANIFEST.json` records SHA-256 hashes. It omits generated TeX build clutter and the archive itself.

## Completed preparation

Definitions are copied verbatim into the independent Challenge, which imports only Mathlib. The Solution imports the proof library and never imports the Challenge. Statement synchronization and independent exact Python checks pass. The proof source contains no admissions or additional axioms; intentional `sorry` placeholders occur only in Challenge targets.

## Formal validation still pending

```sh
python checks/verify.py
python checks/source_audit.py
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/QDSInformation/comparator.json
```

The first two commands have passed. The Lean/Comparator commands have **not** been run. The package is prepared for that verification workflow; verified submission status and Palomar acceptance are not claimed.
