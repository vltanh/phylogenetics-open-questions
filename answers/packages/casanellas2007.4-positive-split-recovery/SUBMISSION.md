# Palomar handoff

The answer to `casanellas2007.4` is **Partial**. The literature establishes recovery in the positive group-based model. Local verification concerns the attributed reconstruction.

The project is `answers/packages/casanellas2007.4-positive-split-recovery/lean`.

Comparator configuration: `lean/palomar/PositiveSplitRecovery/comparator.json`.

Metadata: `lean/palomar/PositiveSplitRecovery/formalization.yaml`.

The Challenge and Solution import Mathlib and independently define the recursive cube and split operations. Their theorem signatures match the library. Only the Challenge uses target placeholders.

The archive `submission.zip` includes the source, PDF and payload manifest `MANIFEST.sha256`. Run `python checks/package.py` to reproduce it and `python checks/package.py --verify` to check byte identity.

## Local verification

**AI reviewed and Lean verified.** The pinned Lake build passes. The transitive axiom audit of the library and Solution found no dependencies outside `propext`, `Classical.choice` and `Quot.sound`. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

The rational hidden-state and Walsh checks, statement synchronization, admission scan and v0.4 schema validation pass. The [coverage map](docs/COVERAGE.md) lists the assumptions and links the paper to the proof declarations.
