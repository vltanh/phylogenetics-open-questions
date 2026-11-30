# Palomar submission package

Project path: `jansson2023.6-internal-node-triplet-distance/lean`.

The archive `submission.zip` contains the complete manuscript, Lean project,
implementation, exact checks and SHA-256 manifest. The Lean subdirectory is
self-contained and pins the same Lean/Mathlib version as the Fischer reference.

After unpacking and provisioning the pinned toolchain:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python scripts/source_audit.py
lake env lake comparator --config=palomar/TripletDistance/comparator.json
```

The first build compiles the complete source drafts. Only Challenge theorem
holes are intentional. `Audit.lean` prints axiom dependencies for the library
targets. Comparator is configured for the independent matching targets and
the standard axioms only; NanoDa is enabled.

**Prepared for submission, not submitted or accepted.** Compilation, the axiom
audit, Comparator and NanoDa remain to be run. The registry's source-level
`proved` entries mean that complete proof scripts are supplied, not that kernel
replay has occurred. See `VERIFICATION.md` for the exact formal boundary.
