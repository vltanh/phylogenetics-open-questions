# Palomar submission handoff

The complete source package is `submission.zip`; `submission.sha256` hashes that archive and `submission-files.sha256` hashes every source member. The package is prepared for the next validation stage, not externally submitted.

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

## Pending validation

From `lean/`, a maintainer can build the proof library and Solution, run the axiom script, and invoke the current official Comparator against the provided configuration. Build logs, runtime axiom results and Comparator/NanoDa output should be recorded before upgrading the formal status. No successful build or service check is asserted here.

The external submission should identify the final pushed PR commit, this project root and configuration, include the manuscript and metadata, and retain the explicit source-reviewed/uncompiled status until those checks pass. The paper's cited complexity and algorithmic background are outside the finite target scope. No additional authorization is assumed for contacting the paper's authors or submitting to an external service.
