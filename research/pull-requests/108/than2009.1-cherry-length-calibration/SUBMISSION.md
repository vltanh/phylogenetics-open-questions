# Palomar handoff

- Project path: `than2009.1-cherry-length-calibration/lean`
- Challenge: `palomar/CherryCalibration/Challenge.lean`
- Solution: `palomar/CherryCalibration/Solution.lean`
- Configuration: `palomar/CherryCalibration/comparator.json`
- Metadata: `palomar/CherryCalibration/formalization.yaml`
- Lean/Mathlib: `v4.37.0-rc1`, with copied reference dependency pins.
- Targets: 21, listed in `checks/targets.json`.

The package is prepared for validation and submission. No external submission has been made. Compilation was intentionally omitted at the user's request; the commands below are future verification steps, not completed checks.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
lake env lake comparator --config=palomar/CherryCalibration/comparator.json
```

Only standard axioms are permitted by Comparator. The audit must confirm actual dependencies after compilation. Source checks establish exact copied definitions and target headers, but do not establish elaboration or kernel acceptance.

The formal model is the paper's explicit finite first-event continuation system. The raw MSC-to-kernel probability construction is outside the Lean project and must remain visible as a formal boundary in any submission description. Likewise, the binomial confidence theorem is credited background; its deterministic calibration consequence is formalized.

## Reproducible archive

`submission.zip` contains the complete question directory, including the manuscript,
proof draft, validation scripts, metadata, dependency pins and license.
`submission-manifest.json` records every payload file's SHA-256 hash.

```sh
python3 checks/build_submission.py
python3 checks/build_submission.py --check
```

The archive excludes build caches, PDF intermediates and its own checksum.
