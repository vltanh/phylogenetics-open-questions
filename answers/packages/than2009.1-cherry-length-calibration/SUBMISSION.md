# Palomar handoff

- Project path: `drafts/than2009.1-cherry-length-calibration/lean`
- Challenge: `palomar/CherryCalibration/Challenge.lean`
- Solution: `palomar/CherryCalibration/Solution.lean`
- Configuration: `palomar/CherryCalibration/comparator.json`
- Metadata: `palomar/CherryCalibration/formalization.yaml`
- Lean/Mathlib: `v4.37.0-rc1`, with copied reference dependency pins.
- Targets: 21, listed in `checks/targets.json`.

The commands below reproduce the pinned build, dependency audit and source
synchronization. The package has not been submitted to an external registry.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
```

The enforcing audit checked 125 library and Solution declarations against the
standard axiom allowlist. Sandboxed Comparator with Lean's default kernel
accepted all 21 theorem targets from separate Challenge and Solution exports.
The tracked configuration enables NanoDa. The local run disabled it.

The formal model is the paper's explicit finite first-event continuation system. The raw MSC-to-kernel probability construction is outside the Lean project and must remain visible as a formal boundary in any submission description. Likewise, the binomial confidence theorem is credited background; its deterministic calibration consequence is formalized.

## Reproducible archive

`submission.zip` contains the complete question directory, including the manuscript,
Lean proofs, validation scripts, metadata, dependency pins and license.
`submission-manifest.json` records every payload file's SHA-256 hash.

```sh
python3 checks/build_submission.py
python3 checks/build_submission.py --check
```

The archive excludes build caches, PDF intermediates and its own checksum.
