# Prepared Palomar submission

**Partial result; uncompiled Lean proof draft.** No Palomar submission or acceptance has occurred.

The deterministic `submission.zip` contains the complete question directory, paper, independent Challenge/Solution, pinned Lean project, scripts and source checks. `SHA256SUMS` records the archive digest; `MANIFEST.sha256` records payload file digests, and a copy of the manifest is included at archive root.

- Project path: `leimeister2017.1-holdout-calibration/lean`
- Metadata: `palomar/HoldoutCalibration/formalization.yaml`
- Comparator: `palomar/HoldoutCalibration/comparator.json`
- Challenge module: `HoldoutCalibration.Challenge`
- Solution module: `HoldoutCalibration.Solution`
- Targets: 47, in namespace `HoldoutCalibrationChallenge`
- Lean/Mathlib: `v4.37.0-rc1` with the exact Mathlib revision in `lake-manifest.json`

Rebuild from the question directory with `python3 checks/package_submission.py`. After extraction, run the commands in the main README for Lean, the axiom audit and Comparator. Elaboration, kernel checking, Comparator and NanoDa remain outstanding. Inspect the finite model and source boundary before submitting; the broader FSWM problem is not claimed solved.
