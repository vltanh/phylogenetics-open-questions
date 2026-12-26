# Palomar source submission package

This directory follows `fischer2025-perfect.3-fixing-taxon-extremum/`.
The [submission archive](palomar-submission.zip) contains the manuscript,
Lean proof drafts, executable checks, pinned build inputs, and **19
matching Challenge/Solution targets**. The Lake project remains under `lean/`.

## Status and scope

Prepared as a **source-reviewed, uncompiled research draft**. Mathematical
and Lean-source review, independent finite checks, exact target matching,
admission scans and official v0.4 metadata-schema validation have run.
Lean elaboration, kernel axiom inspection and Comparator execution have not
run. No Palomar submission or acceptance has occurred.

The manuscript's correspondence table states the exact formal scope.
Tree representation, graph projection, implementation and runtime arguments
explicitly marked there remain paper proofs. The archive does not certify
a successful build or the absence of problems that compilation may expose.
Dependencies are pinned in the manifest and must be fetched; they are not
vendored in this source archive.

## Entry points

- Manuscript: `docs/paper.pdf` and `docs/paper.tex`.
- Lake project: `lean/`.
- Challenge: `lean/palomar/OptimalRemoval/Challenge.lean`.
- Solution: `lean/palomar/OptimalRemoval/Solution.lean`.
- Comparator: `lean/palomar/OptimalRemoval/comparator.json`.
- Metadata: `lean/palomar/OptimalRemoval/formalization.yaml`.
- Review receipt: `checks/package_verification.json`.
- Executable verification: commands and scope in [README.md](README.md).

The Challenge imports canonical theorem-free local definitions. Intentional
placeholders occur only in Challenge; the proof library and Solution have
no admitted proofs or custom axioms. Configured permitted standard axioms
are `propext`, `Classical.choice` and `Quot.sound`; their actual kernel audit
is pending.

## Reproduce the static source audit

From this directory:

```sh
python lean/scripts/check_package.py
```

The optional `--schema PATH` argument validates metadata against a local
copy of the official v0.4 schema and requires PyYAML and jsonschema. The
schema URL and exact SHA-256 used for the recorded check are in the review
receipt. A static audit does not elaborate Lean.

## Build and compare when compilation is requested

From this directory:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/OptimalRemoval/comparator.json --json
```

These commands are prepared for later use and were not run. Keep the
Challenge, Solution, metadata and paper aligned if any statement changes.

## Archive integrity

From this directory, `sha256sum -c submission.sha256` checks the archive.
After extraction, `sha256sum -c manifest.sha256` checks every archived
source and manuscript. Caches, downloaded dependencies and temporary build
files are excluded. To regenerate from the full repository:

```sh
python scripts/package_gdl_drafts.py swenson2012-gene.1-all-optimal-removals
```

Refresh the relevant review receipts before regenerating a changed package.
