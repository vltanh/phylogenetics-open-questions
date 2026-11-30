# Palomar submission package — Partial

Question: `collienne2021.2`.
Project path: `collienne2021.2-weighted-cluster-obstruction/lean`.

This package proves, in a complete **source-reviewed but uncompiled draft**, a
uniform high-weight obstruction: every `rho>1` admits ranked trees for which all
shared-cherry preserving paths are more expensive than an explicit path that
breaks the cherry. The original weighted classification remains **Partial**.

## Files

- `Challenge.lean`: only Mathlib imports; independently copied literal definitions;
  16 intentional target placeholders.
- `Solution.lean`: exactly matching theorem headers; imports the proof library,
  not Challenge, and has no proof placeholders.
- `comparator.json`: all 16 targets, the standard permitted axioms, NanoDa enabled
  for the future verification stage.
- `formalization.yaml`: official v0.4 metadata, manuscript alignment, explicit
  result/proof status, provenance and prior work.
- `../../scripts/Audit.lean`: prospective enforcing dependency/axiom audit for all
  submission targets.
- `../../scripts/sync_challenge_defs.py`: exact copied-definition check.

## Completed preparation

The statement headers and copied definitions match. Proof-bearing files have no
admissions, declared axioms, unsafe definitions or native-decision shortcuts.
The lockfile pins Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` and
Lean `v4.37.0-rc1`. Metadata passed the official v0.4 schema. The paper and exact
independent verification scripts are included outside the Lean project directory.

## Remaining formal execution

Run from the project directory in an environment supporting the pinned toolchain:

```sh
lake exe cache get
lake build
python3 scripts/sync_challenge_defs.py --check
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/WeightedCluster/comparator.json
```

Only after those commands pass should the package be described as kernel-verified
or Comparator/NanoDa-verified. Resolve any elaboration issues without weakening
statements or changing the literal ranked-tree interpretation; update both
Challenge and Solution if a substantive statement correction is necessary.

No external Palomar submission, author endorsement, human review or acceptance
has been performed or implied. The prepared archive is a review/submission
artifact, not evidence of acceptance.
