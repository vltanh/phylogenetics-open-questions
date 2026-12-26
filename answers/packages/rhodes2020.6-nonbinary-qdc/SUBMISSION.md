# Palomar submission package

**Question:** `rhodes2020.6`. **Partial result.**

The archive `submission.zip` contains this question directory, including the paper, checked algorithm, pinned Lean project, and complete Palomar inputs. `manifest.json` records source hashes and `submission.sha256` records the archive hash.

## Project and targets

- Project path: `answers/packages/rhodes2020.6-nonbinary-qdc/lean`.
- Challenge module: `NonbinaryQDC.Challenge`.
- Solution module: `NonbinaryQDC.Solution`.
- Comparator: `lean/palomar/NonbinaryQDC/comparator.json`.
- Metadata: `lean/palomar/NonbinaryQDC/formalization.yaml`.

The Challenge imports Mathlib and includes an exact copy of the statement definitions. The Solution imports the proof library and has matching theorem signatures. The metadata identifies the external inputs to the MSC application.

## Completed checks

Exact arithmetic checks validate the local cutoff, sharp boundary, independently calculated metrics, and all nonbinary trees on four through seven taxa. Definition synchronization, theorem-signature comparison, package integrity, and absence of proof admissions outside the Challenge are checked by the provided scripts.

## Local verification

The pinned Lake build passes. The transitive axiom audit of the library and Solution found no dependencies outside `propext`, `Classical.choice` and `Quot.sound`. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python scripts/sync_challenge_defs.py --check
lake comparator --config=palomar/NonbinaryQDC/comparator.json
```

From the question directory, reproduce the non-Lean checks and archive with:

```sh
python checks/verify.py
python checks/static_package.py
python checks/package.py
```
