# Palomar submission package

**Result status: Partial. Formalization status: source-reviewed, uncompiled draft.**

The directory follows the requested `fischer2025-perfect.3-fixing-taxon-extremum` layout. It contains the complete paper, exact checks, canonical definitions, substantive proof sources, independent Challenge, matching Solution, pinned dependency manifest, comparator configuration and v0.4 metadata. No external Palomar submission has been made.

## Paths

| Item | Path from this directory |
| --- | --- |
| Project path | `lean` |
| Entry point | `lean/JCFibres/Main.lean` |
| Challenge | `lean/palomar/JCFibres/Challenge.lean` |
| Solution | `lean/palomar/JCFibres/Solution.lean` |
| Comparator | `lean/palomar/JCFibres/comparator.json` |
| Metadata | `lean/palomar/JCFibres/formalization.yaml` |
| Future axiom audit | `lean/scripts/Audit.lean` |
| Deterministic archive | `submission/palomar-package.zip` |
| Source-file checksums | `submission/manifest.json` |

The Challenge imports only `JCFibres.Defs` and `JCFibres.WitnessDefs`. Neither file contains a research-result theorem. The Solution imports `JCFibres.Main` and never imports the Challenge. Every selected header is copied verbatim from its substantive proof declaration. The 23 Challenge holes are intentional.

## Reproduction without Lean

```sh
python3 checks/verify.py
python3 lean/scripts/check_sources.py
python3 lean/scripts/sync_submission.py --check
python3 checks/package.py
```

The package script writes a deterministic ZIP and SHA-256 manifest, then verifies every archived file against the source bytes. It excludes caches, TeX auxiliaries and the archive itself. `formalization.yaml` was validated against the official [v0.4 schema](https://github.com/mathlib-initiative/formalization.yaml/blob/main/schema/v0.4.schema.json).

## Later compilation and submission checks

The following commands are supplied for a future Lean-enabled check; they were **not run** in this research session:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/JCFibres/comparator.json
```

The last command needs Comparator available in the checking environment, and its sandbox/NanoDa prerequisites. The configuration requests NanoDa and permits only Lean's standard `propext`, `Quot.sound` and `Classical.choice` axioms. These settings do not assert that a check has succeeded.

Lean and Mathlib are pinned to `v4.37.0-rc1`. The Mathlib commit is `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The ZIP is a prepared submission artifact; it is not evidence of acceptance by Palomar.
