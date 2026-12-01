# Palomar submission handoff

The complete source package is `submission.zip`; `submission.sha256` hashes that archive and `submission-files.sha256` hashes every source member. The archive contains the locally verified proof package.

## Project inputs

| Input | Path from this directory |
|---|---|
| Lean project root | `lean/` |
| Challenge | `lean/palomar/NoisyOrder/Challenge.lean` |
| Solution | `lean/palomar/NoisyOrder/Solution.lean` |
| Comparator configuration | `lean/palomar/NoisyOrder/comparator.json` |
| Metadata | `lean/palomar/NoisyOrder/formalization.yaml` |
| Paper | `docs/paper.pdf` |
| Proof source | `lean/NoisyOrder/Main.lean` |

There are 20 targets. Challenge includes independent definitions and imports only Mathlib. Solution uses the matching library proofs. The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`; the configuration enables NanoDa. All `.lean` files use `module` at the top, and the submitted Challenge satisfies the documented size limits.

## Reproduce completed local checks

```sh
python checks/verify.py
python checks/independent_literal_check.py
python lean/scripts/sync_challenge_defs.py --check
python checks/audit.py
python checks/package.py --check
```

To validate metadata against an official local schema checkout, additionally run:

```sh
python checks/audit.py --schema /path/to/formalization.yaml/schema/v0.4.schema.json
```

## Pinned build and dependency audit

From the Lean project:

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
```

All 20 targets passed the pinned build and sandboxed Comparator with Lean's
default kernel. The enforcing audit covered 98 library and Solution
declarations. The recorded Comparator run used independent Challenge and
Solution exports with NanoDa disabled. The checked-in configuration enables
NanoDa. The manuscript cites the complexity and algorithmic background for
its finite results. There has been no external registry submission.
