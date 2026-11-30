# Palomar submission package

**Original question: Partial. Claimed result: uniform three-state, equal-edge
Fitch reconstruction above the stated algebraic boundary.**

This package follows the layout of
`fischer2025-perfect.3-fixing-taxon-extremum`. It is prepared for review and
submission; no external submission or acceptance has occurred.

## Contents

- `docs/paper.pdf` and `docs/paper.tex`: complete manuscript.
- `lean/ThreeStateFitch/`: finite-law definitions and complete source proof drafts.
- `lean/palomar/ThreeStateFitch/Challenge.lean`: independent copied definitions
  and 26 target statements with intentional proof placeholders.
- `lean/palomar/ThreeStateFitch/Solution.lean`: the corresponding proof wrappers.
- `lean/palomar/ThreeStateFitch/comparator.json`: paired target configuration and
  axiom policy.
- `lean/palomar/ThreeStateFitch/formalization.yaml`: official v0.4 metadata,
  mathematical scope, statement mapping, and uncompiled verification status.
- `lean/lean-toolchain`, `lean/lakefile.toml`, and `lean/lake-manifest.json`:
  the pinned Lean/Mathlib project.
- `checks/`: exact mathematical checks and reproducible package tooling.
- `submission.zip`, `submission.sha256`, and `checks/artifact_manifest.json`:
  deterministic archive, SHA-256 receipt, and file manifest.
- `COVERAGE.md`, `STATUS.md`, and `VERIFICATION.md`: theorem correspondence,
  remaining questions, and the limits of completed verification.

## Build and check the package

From the question directory:

```bash
python3 checks/verify.py
python3 checks/check_tube.py
python3 lean/scripts/sync_tube_data.py --check
python3 lean/scripts/sync_submission.py --check
python3 checks/make_submission.py
python3 checks/check_package.py
```

The last command checks the metadata schema, source/target synchronization,
and manifest/archive consistency. Regenerate the archive whenever a source or
manuscript file changes. These commands do not compile Lean or execute the
formal Comparator.

## Formal checks to run subsequently

From the question directory:

```bash
cd lean
lake build
lake env lean scripts/Audit.lean
```

Run Comparator against `palomar/ThreeStateFitch/comparator.json`, followed by
the applicable NanoDa workflow. These formal checks were not executed during
preparation. Until they pass, retain the **source-reviewed, uncompiled** status.

The package's main target is the all-height sufficient reconstruction theorem,
not a sharp phase transition or a solution for general edge weights. Preserve
the Partial status of the original catalogue question in any submission.
