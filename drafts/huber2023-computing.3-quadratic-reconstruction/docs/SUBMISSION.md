# Palomar submission package

The package follows the reference layout `fischer2025-perfect.3-fixing-taxon-extremum`. It contains a substantive Lean development, an independent challenge importing only Mathlib, an independently imported solution, v0.4 formalization metadata, a comparator configuration, an axiom-audit script, the draft paper and reproducible computational checks.

## Submission contents

- Project root: `lean/`.
- Challenge module: `QuadraticConsensus.Challenge`.
- Solution module: `QuadraticConsensus.Solution`.
- Comparator configuration: `lean/palomar/QuadraticConsensus/comparator.json`.
- Metadata: `lean/palomar/QuadraticConsensus/formalization.yaml`.
- Main result: `QuadraticConsensusChallenge.exact_source_algorithm3`.
- Additional target count: 11; total: 12.
- Paper: `docs/paper.pdf`; editable source: `docs/paper.tex`.
- Archive: `submission/palomar-submission.zip`.

Toolchain and Mathlib manifest are pinned to the same versions as the requested reference layout: Lean `v4.37.0-rc1`, Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

## Reproduce the Lean build

From `lean/`, a later reviewer may install the pinned dependencies, run `lake build`, run `lake env lean scripts/Audit.lean`, and invoke the Palomar/comparator runner with `palomar/QuadraticConsensus/comparator.json`. Comparator tool invocation depends on the runner's installation. The pinned build and axiom audit passed for all 12 Solution targets. Comparator and NanoDa remain pending.

The only `sorry` occurrences in Lean source are the 12 deliberate challenge targets. The library and solution contain complete proof bodies. The archive includes the pinned source bundle.

## Rebuild the portable bundle

From the question directory:

```sh
python3 lean/scripts/sync_challenge_defs.py --check
python3 checks/check_package.py
python3 checks/verify.py --write
python3 checks/make_submission.py
```

The archive uses fixed timestamps and includes its manifest. It does not include dependencies, downloaded source PDFs, Python caches or LaTeX temporary files. No external submission has been made.
