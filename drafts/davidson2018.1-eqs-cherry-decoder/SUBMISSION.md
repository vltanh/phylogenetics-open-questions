# Palomar package and reproduction

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`.

## Coordinates

- Project directory: `davidson2018.1-eqs-cherry-decoder/lean`
- Challenge module: `EQSCherry.Challenge`
- Solution module: `EQSCherry.Solution`
- Target namespace: `EQSCherryChallenge`
- Comparator configuration: `palomar/EQSCherry/comparator.json`
- Metadata: `palomar/EQSCherry/formalization.yaml`
- Targets: 45; the independent Challenge imports only Mathlib.
- Lean toolchain: `leanprover/lean4:v4.37.0-rc1`
- Mathlib revision: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`

The publication integration records immutable repository/archive coordinates separately. Do not use a moving branch name as the final submission snapshot. The repository root Apache-2.0 `LICENSE` accompanies any isolated submission source tree.

## Checks already run

```sh
python checks/verify.py
python checks/verify_qmc_guard.py
python checks/verify_robust.py
python checks/deep_output.py
python lean/scripts/sync_challenge_defs.py --check
python lean/scripts/check_package.py
```

These are Python and source checks. They do not run Lean.

## Commands prepared for the next verification stage

The following commands were **not executed** for this draft. From the `lean` directory, in an environment with the pinned toolchain, network/dependencies and Comparator prerequisites:

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
# Run the official Palomar Comparator with the supplied JSON in its supported sandbox.
```

The Comparator configuration enables NanoDa. The Challenge and Solution are deliberately separate environments: importing both at once would duplicate the Challenge definitions and declarations. The Solution imports the proof library; the Challenge imports only Mathlib and restates the same definitions. `scripts/sync_challenge_defs.py --check` checks the shared definition copy, and `scripts/check_package.py` checks the exact target headers against the library and Solution.

The final submission should record any successful compiler/kernel/Comparator receipts and update the uncompiled status only after those tools actually succeed. No submission has been made by this package.

## Archive and immutable source

`PALOMAR_SUBMISSION.json` in the review branch records the exact repository commit and repository-relative project, comparator, and metadata paths. The isolated source snapshot contains only this question directory and the repository root `LICENSE`, excluding unrelated historical Lean sources. Its reviewed sources are identical to those in the review branch; generated handoff receipts and archives are added afterward.

Run `python3 checks/build_submission.py` to reproduce the deterministic `submission.zip`. `MANIFEST.sha256` lists the archived source hashes and root license; `submission.zip.sha256` records the archive hash. The ZIP includes the immutable source coordinates and is prepared for subsequent checking and submission.


The weighted continuation adds 17 targets to the original 23: local margin preservation and minimum-support recovery, global contamination and deletion/insertion consequences, and the explicit equality-margin failure. It also adds `robust_decoder.py` and its exact rational tests. The submission receipt and archive checksums identify the revised source snapshot; the proof status remains source-reviewed and uncompiled.

The QMC closure adds five targets for the actual pair-child projection, literal split-family graft, and complete guarded executions with zero ordinary-oracle calls. The mathematical result is **Claimed** for `davidson2018.1` through its EQS arm. This classification is independent of the unchanged source-reviewed, uncompiled Lean verification status. The separate linear-size encoding arm and unmodified QMC are not claimed.
