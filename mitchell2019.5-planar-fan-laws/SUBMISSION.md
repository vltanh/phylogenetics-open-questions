# Palomar submission package

Status: **prepared source draft, not submitted**. Original research question Partial; planar mathematical theorems Claimed. The formal scope is the 18 independent component targets in `lean/palomar/PlanarFan/Challenge.lean`, exactly mirrored in `Solution.lean`.

Project path: `mitchell2019.5-planar-fan-laws/lean`.

- Lean: `leanprover/lean4:v4.37.0-rc1`.
- Mathlib: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
- Metadata: `palomar/PlanarFan/formalization.yaml`, official v0.4 schema.
- Comparator: `palomar/PlanarFan/comparator.json`.
- Future permitted axioms: `propext`, `Classical.choice`, `Quot.sound`.
- Full theorem correspondence and remaining formal bridges: README and paper Section 5.

## Executed static checks

```sh
python checks/verify.py
python lean/scripts/sync_targets.py --check
python checks/static_check.py
python checks/build_submission.py
```

## Future kernel and comparison checks

These commands are provided for the next verification stage; they were **not run** in this work.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/PlanarFan/comparator.json
```

The Comparator is configured with NanoDa enabled. A configured check is not an executed or accepted check. Resolve any elaboration/API issues before an external formalization submission. The source-only review cannot replace that gate.

The reproducible ZIP includes the manuscript, proof project, calculator, provenance and verification records. `manifest.sha256` records payload files and `submission.zip.sha256` records the archive. The ZIP excludes itself, the checksum/manifest files, PDF build auxiliaries, caches and temporary output.
