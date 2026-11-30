# Submission package

**Research status: Partial.** An explicit data-requirement guarantee for identical finite population-specific rate laws drawn independently across populations and loci; arbitrary within-locus site dependence is allowed. The claim status is separate from the uncompiled formal-verification status. See [STATUS.md](STATUS.md).

This directory follows the `fischer2025-perfect.3-fixing-taxon-extremum` layout. It is prepared for Palomar review, with complete source proof drafts and explicit uncompiled status. No external submission has been made.

## Entry points

| Field | Value |
| --- | --- |
| Catalogue question | `metal.1` |
| Project path in repository | `metal.1-random-rates/lean` |
| Challenge module | `RandomRates.Challenge` |
| Solution module | `RandomRates.Solution` |
| Challenge namespace | `RandomRatesChallenge` |
| Comparator configuration, relative to project | `palomar/RandomRates/comparator.json` |
| Registry metadata, relative to project | `palomar/RandomRates/formalization.yaml` |
| Principal targets | 32 |
| All theorem headers | 102 |
| Lean | `leanprover/lean4:v4.37.0-rc1` |
| Mathlib | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |
| License | Apache-2.0 |

The complete target-to-module list is in [`lean/scripts/targets.json`](lean/scripts/targets.json). [`docs/PROOF_MAP.md`](docs/PROOF_MAP.md) relates the targets to the paper and records the external mathematical background.

Both submission modules import only Mathlib. The Solution repeats the full proof development in the challenge namespace and imports neither Challenge nor the project library. The Challenge preserves all definitions and statement headers but replaces theorem proofs with deliberate placeholders. The synchronization script preserves namespaces and section binders, including the probability-space and finite-index assumptions in the concentration theorems.

## Completed checks

The independent rational verifier, implementation example, statement/definition synchronization, metadata schema validation, and rendered paper inspection were run. No Lean compiler, kernel proof check, axiom audit, Comparator or NanoDa execution was run. The metadata and README consistently mark this distinction.

```sh
python3 checks/verify.py
python3 checks/metal.py checks/example.json
python3 lean/scripts/sync.py --check
```

To regenerate the independent submission sources after editing a Lean library module:

```sh
python3 lean/scripts/sync.py
```

## Deferred formal checks

These commands are supplied for the recipient. They have **not** been executed in this work, because the requested deliverable is an uncompiled draft.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/RandomRates/comparator.json
```

The Comparator needs its standard environment, including `bubblewrap` where applicable. Its configuration requests NanoDa and permits only the standard axioms `propext`, `Quot.sound` and `Classical.choice`. Passing these checks has not been asserted.

## Archive

The directory includes a deterministic archive builder:

```sh
python3 checks/package_submission.py
python3 checks/package_submission.py --check
```

It produces `submission.zip`, `submission.zip.sha256` and `SUBMISSION_FILES.sha256`, excluding temporary compiler and LaTeX outputs. The coordinating agent creates the final archive after review. Rebuild it after any change to a packaged file.

## Scope for reviewers

The submitted claims concern finite population-specific rate laws, independent environments across populations and loci, and the same population laws at each locus. The paper credits deterministic-rate METAL, fixed-class nonclock log-det additivity, the known correlated-rate obstruction, concentration theory and the classical neighbor-joining reconstruction theorem as prior work. The new claims and the exact formalization boundary are itemized in the proof map.
