# Palomar review package

**Catalogue question: Partial. Scoped results: Claimed. Formal verification: uncompiled draft.**

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`. `submission.zip` contains the complete manuscript, proof project, independent Challenge/Solution, v0.4 metadata, exact checks, executable evaluator, source audit, coverage map, independent reviews, and license. Its deterministic member list and SHA-256 hashes are recorded in `submission-manifest.json`; the archive checksum is in `submission.zip.sha256`.

Unzip the archive and use `lean/` as the Lake project root.

| Item | Path |
|---|---|
| Paper | `docs/paper.pdf`, `docs/paper.tex` |
| Lake project and pinned dependencies | `lean/lakefile.toml`, `lean/lean-toolchain`, `lean/lake-manifest.json` |
| Challenge | `lean/palomar/CompleteHistory/Challenge.lean` |
| Solution | `lean/palomar/CompleteHistory/Solution.lean` |
| Comparator | `lean/palomar/CompleteHistory/comparator.json` |
| v0.4 metadata | `lean/palomar/CompleteHistory/formalization.yaml` |
| Axiom audit entry point | `lean/scripts/Audit.lean` |
| Theorem correspondence | `COVERAGE.md` |

The Challenge imports only Mathlib. The Solution imports the library, not the Challenge. The complete shared definition block and target headers are synchronized from the canonical sources. Source placeholders occur only in the Challenge.

## Checks performed

```sh
python3 checks/verify.py
python3 checks/independent_review.py --compact
python3 lean/scripts/sync_targets.py --check
python3 checks/verify_package.py
python3 checks/build_submission.py --check
```

The metadata/package checker requires `jsonschema`; the exact numerical checks and archive builder use only the Python standard library. The bundled schema is the official v0.4 schema from the formalization.yaml project. Metadata is JSON-form YAML, valid under YAML 1.2.

## Later formal validation

These commands are supplied for the recipient and were **not run**:

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
```

After a successful build, run the installed Comparator on `palomar/CompleteHistory/comparator.json` and perform NanoDa verification using that installation's documented command. `enable_nanoda: true` requests a future check; it is not an executed verification. The permitted axiom list contains only `propext`, `Quot.sound`, and `Classical.choice`; transitive axiom dependencies have not been measured.

This package is ready for a reviewer to build and assess. It has not been submitted to or accepted by an external service. Source-reviewed drafts can still contain elaboration errors.

### Root-prior addendum outside the frozen baseline archive

The post-baseline `docs/prior-extension.md`, `src/prior_accuracy.py`, `checks/prior_verify.py`, and `lean/CompleteHistory/Prior.lean` are a separate research continuation in this same question directory. The prior `submission.zip` remains byte-for-byte the 43-target uniform-root package. **Do not describe it as an archive of the new addendum** until the additional formal targets, new paper and manifest are integrated. This scope boundary is intentional and transparent.
