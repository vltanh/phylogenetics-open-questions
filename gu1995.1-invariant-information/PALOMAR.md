# Palomar submission package

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`:

- `lean/InvariantInfo/`: canonical definitions and candidate proofs.
- `lean/palomar/InvariantInfo/Challenge.lean`: Mathlib-only independent challenge; copied canonical definitions and 41 intentional theorem holes.
- `lean/palomar/InvariantInfo/Solution.lean`: identical statements proved from the candidate library.
- `comparator.json`: all 41 targets, all 31 canonical definitions, only `propext`, `Quot.sound`, and `Classical.choice` permitted; Nanoda enabled.
- `formalization.yaml`: validated against the bundled official v0.4 schema.
- `lean/scripts/Audit.lean`: prepared all-library dependency and axiom audit, adapted from the reference directory.

## Current state

Source reviewed and statically checked. **No compilation, kernel audit, comparator, Nanoda, or upload was run.** A no-hole source scan is not a machine proof. The package is ready for submission preparation; successful formal acceptance remains to be checked by the recipient's Lean/Palomar environment.

The pin is `leanprover/lean4:v4.37.0-rc1` with Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` and the reference layout's transitive manifest. No unpinned dependency update is required.

## Static local checks already exercised

```bash
python3 checks/verify.py
python3 checks/package.py --check
```

## Deferred formal checks

From `lean/`, an environment with the pinned toolchain and dependencies can run:

```bash
lake build
lake env lean scripts/Audit.lean
```

Supply `lean/palomar/InvariantInfo/comparator.json` to the Palomar Comparator workflow. Its independent Challenge must remain separate from the Solution imports. The schema metadata describes the source-review status and does not label targets kernel-checked. Consult the receiving service's current upload mechanism; no upload is implied by providing this archive.

## Archive

`submission/gu1995.1-invariant-information.zip` contains the complete directory except the archive itself, its outer checksum, temporary PDF build files, and the Python cache. ZIP entries use a fixed timestamp and sorted paths. `submission/MANIFEST.sha256` hashes all payload files other than itself; the ZIP includes that manifest. `submission/gu1995.1-invariant-information.zip.sha256` records the outer hash. Rebuild with `python3 checks/package.py`, and verify reproducibility with `--check`.

Official schema source: <https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/formalization.schema.json>. The bundled v0.4 snapshot has SHA-256 `69377af4b43a5eadc5525b43567b2ebf78f03864edb77d9b05ed10a9e497201c`.
