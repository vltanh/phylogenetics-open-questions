# Palomar submission package

**Question:** `rhodes2020.6`. **Status:** Partial; new finite theorem targets Claimed.

The archive `submission.zip` contains this question directory, including the paper, checked algorithm, pinned Lean project, and complete Palomar inputs. `manifest.json` records source hashes and `submission.sha256` records the archive hash.

## Project and targets

- Project path: `rhodes2020.6-nonbinary-qdc/lean`.
- Challenge module: `NonbinaryQDC.Challenge`.
- Solution module: `NonbinaryQDC.Solution`.
- Comparator: `lean/palomar/NonbinaryQDC/comparator.json`.
- Metadata: `lean/palomar/NonbinaryQDC/formalization.yaml`.

The Challenge imports Mathlib and includes an exact copy of the statement definitions. The Solution imports the proof library; its theorem signatures match the Challenge. The metadata describes the finite theorem scope and the external bridges rather than representing a full formalization of the MSC process.

## Completed checks

The mathematical arguments and Lean proof scripts were source-reviewed. Exact arithmetic checks validate the local cutoff, sharp boundary, independently calculated metrics, and all nonbinary trees on four through seven taxa. Definition synchronization, theorem-signature comparison, package integrity, and absence of proof admissions outside the Challenge are checked by the provided scripts.

## Validation still required

Lean compilation was not requested and has **not** run. Kernel checking, axiom audit, Comparator, and NanoDa have **not** run. Run the following in an environment with the pinned dependencies before treating the package as accepted or kernel-certified:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python scripts/sync_challenge_defs.py --check
lake env lake comparator --config=palomar/NonbinaryQDC/comparator.json
```

From the question directory, reproduce the non-Lean checks and archive with:

```sh
python checks/verify.py
python checks/static_package.py
python checks/package.py
```

This is a prepared submission bundle; it has not been submitted to an external service. No author endorsement or human review is implied.
