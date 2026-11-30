# Palomar submission package

The package is prepared for submission. It has not been submitted or accepted.
The proof is a mathematically reviewed, source-reviewed **uncompiled draft**.

- Project path: `castles.5-balanced-moment-fibres/lean`
- Challenge: `palomar/BalancedMoments/Challenge.lean`
- Solution: `palomar/BalancedMoments/Solution.lean`
- Configuration: `palomar/BalancedMoments/comparator.json`
- Metadata: `palomar/BalancedMoments/formalization.yaml`
- Targets: 19 declarations covering the model identities, complete fibres,
  open intervals, positive witnesses, and linear-contrast characterization.
- Compiler: `leanprover/lean4:v4.37.0-rc1`
- Mathlib commit: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`

Both independent modules import only Mathlib. Their definitions and target
statements are generated from the reviewed library; the independent Solution
contains the proof scripts themselves. No library theorem is used as an opaque
assumption by the Challenge. Intentional Challenge placeholders are the only
admissions in the project.

## Before external submission

From the `lean` directory, in an environment supporting the official sandbox:

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python scripts/sync_submission.py --check
lake env lake comparator --config=palomar/BalancedMoments/comparator.json
```

Do not weaken the comparator or allowed axiom list if a check fails. Resolve
elaboration or mathematical issues, synchronize the independent copies, then
rebuild the archive. The current package does not claim those commands passed.

From the question directory:

```sh
python checks/verify.py
python checks/package.py
python checks/package.py --check
```

`submission.zip` is deterministic. `SHA256SUMS` covers its source members;
`submission.zip.sha256` records the archive hash. Submission should identify the
immutable PR head commit and the project path above.
