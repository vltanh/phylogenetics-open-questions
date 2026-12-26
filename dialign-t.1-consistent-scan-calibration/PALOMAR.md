# Prepared Palomar package

The project root for submission is **`dialign-t.1-consistent-scan-calibration/lean`**. The package has not been submitted.

| Input | Path relative to the Lean project |
|---|---|
| Challenge | `palomar/ConsistentScan/Challenge.lean` |
| Solution | `palomar/ConsistentScan/Solution.lean` |
| Comparator configuration | `palomar/ConsistentScan/comparator.json` |
| Registry metadata, v0.4 | `palomar/ConsistentScan/formalization.yaml` |
| Toolchain | `lean-toolchain` |
| Dependency lock | `lake-manifest.json` |
| Axiom audit | `scripts/Audit.lean` |

The Challenge imports only Mathlib and independently repeats the model definitions and the complete support proofs needed to construct its embeddings. Its deliberate placeholders are exactly the configured challenge targets. The Solution imports the proof library and supplies the same statements without importing those placeholders. `scripts/sync_interfaces.py --check` verifies that both interfaces and the independent model match their canonical sources.

## Complete the formal validation

The source-only and mathematical checks are recorded in `README.md`. Compilation is intentionally outstanding. From the project root, using the pinned Lean toolchain:

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python scripts/sync_interfaces.py --check
lake env lake comparator --config=palomar/ConsistentScan/comparator.json
```

The Comparator command follows the repository's requested reference layout and requires a compatible Comparator-enabled environment and bubblewrap. Its configuration requests NanoDa. These commands are supplied for the next validation step; none of the compilation, axiom-query, Comparator, or NanoDa commands was executed for this draft. The existing lockfile and toolchain pin are the reproducible dependency specification; avoid updating them while comparing this artifact.

After validation, submit the project path and metadata through the Palomar submission mechanism available to the repository maintainer. No portal authentication, submission, source-author endorsement, or registry acceptance is implied by this archive.

## Rebuild the archive

From the question directory:

```sh
python checks/package_audit.py
python checks/make_submission.py
```

`submission.zip` contains the paper, entire Lean project and Palomar inputs, review notes, executable checks, source/selection audit, and a manifest of SHA-256 hashes. Fixed ZIP timestamps and a sorted file order make regeneration deterministic. The archive and its own checksum file are excluded from its content to avoid recursive packaging.
