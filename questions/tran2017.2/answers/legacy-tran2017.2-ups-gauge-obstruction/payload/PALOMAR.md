# Palomar handoff

**Partial research result; complete source-level proof draft, uncompiled.** No external submission or acceptance is claimed.

## Package

`submission.zip` contains the full question directory payload, including the draft paper, source proof, exact checker, review records, and a SHA-256 source manifest. Its internal paths are relative to this question directory. `submission.zip.sha256` authenticates the archive. The archive builder uses sorted paths, fixed timestamps, and fixed permissions, then reads the archive back and compares every entry with its source bytes.

The submission-facing files are:

- `lean/palomar/UPSGauge/formalization.yaml`: official v0.4 metadata, including provenance and explicit uncompiled status.
- `lean/palomar/UPSGauge/Challenge.lean`: 39 theorem targets and 31 concrete definitions; deliberate target placeholders.
- `lean/palomar/UPSGauge/Solution.lean`: complete independent proof replay, importing only Mathlib.
- `lean/palomar/UPSGauge/comparator.json`: exact theorem targets, no definition holes, standard permitted axioms, NanoDa requested.
- `lean/palomar/UPSGauge/fixed_definitions.json`: names and source hashes of the 31 concrete definitions, checked separately by the package audit.
- `lean/scripts/Audit.lean`: runtime axiom-report commands for a future Lean run.
- `CLAIM_MAP.md`: paper-to-target correspondence and formal scope.

The public reference layout is `fischer2025-perfect.3-fixing-taxon-extremum`. This package keeps its paper/checks/Lean/Palomar organization and immutable dependency manifest.

## Pinned environment

`lean/lean-toolchain` selects `leanprover/lean4:v4.37.0-rc1`. `lean/lake-manifest.json` pins Mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` and all transitive dependencies to full revision hashes. Preserve the manifest when restoring dependencies.

The following commands are a handoff recipe. **They were not run in this task.** Comparator requires a pristine extraction with no preexisting `.lake` directory and its supported Linux sandbox environment, including bubblewrap. Run it before any ordinary Lake build in that extraction. Use a separate extraction for the optional build and axiom audit.

```sh
unzip submission.zip -d comparator-run
(cd comparator-run/lean && lake comparator --config=palomar/UPSGauge/comparator.json)
unzip submission.zip -d build-run
(cd build-run/lean && lake build UPSGauge Palomar)
(cd build-run/lean && lake env lean scripts/Audit.lean)
```

The pinned [Lean 4.37.0-rc1 Comparator CLI documentation](https://github.com/leanprover/lean4/blob/v4.37.0-rc1/src/lake/Lake/CLI/Help.lean) defines `definition_names` as definition **holes** whose Challenge bodies must be `sorry`. This project has no such holes, so the field is empty. Its concrete definitions are matched byte-for-byte after comment removal by `checks/package_audit.py`, independently of that field. Comparator is part of the pinned Lean/Lake toolchain; no additional project dependency is implied.

Any future successful run should be recorded separately with exact tool revisions and logs. The present package is ready to hand to a reviewer for those steps; it does not represent a compiler-verified or externally accepted submission.

## Scope requiring attention

The paper analyzes the published Algorithm 7 formula with existing gaps erased before every NW call. The source leaves this convention unstated and has inconsistent initialization/update orientation elsewhere. The finite alignment model is explicit; biological accuracy and released executable behavior are outside the theorem claims. Ordinary sum-of-pairs regret is credited as known, and the original objective-design question remains open.
