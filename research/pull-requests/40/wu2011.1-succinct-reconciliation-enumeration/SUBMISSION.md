# Palomar source submission package

This directory follows `fischer2025-perfect.3-fixing-taxon-extremum/`.
The archive [palomar-submission.zip](palomar-submission.zip) preserves this
layout and contains the manuscript, Lean sources, executable checks,
pinned build inputs, and **9 Challenge/Solution targets**.

## Status

Prepared for submission as a **source-reviewed, uncompiled research draft**.
Mathematical/source review, computational checks, exact target matching,
admission scans and metadata-schema validation have run. Lean compilation,
Lean-kernel axiom inspection and Comparator execution have not run.
No Palomar submission or acceptance has occurred. The metadata and paper
state these limits; the archive does not certify a successful build.

The manuscript's theorem map is the authority for formalization scope.
Cited background, implementation correspondence and resource arguments
identified there remain paper-level arguments. Dependencies must be fetched
with the pinned toolchain; they are not vendored in the archive.

## Entry points

- Manuscript: `docs/paper.pdf` and `docs/paper.tex`.
- Lake project: `lean/`.
- Challenge: `lean/palomar/SuccinctGDL/Challenge.lean`.
- Solution: `lean/palomar/SuccinctGDL/Solution.lean`.
- Comparator configuration: `lean/palomar/SuccinctGDL/comparator.json`.
- Metadata: `lean/palomar/SuccinctGDL/formalization.yaml` (schema v0.4).
- Check receipts: `checks/package_verification.json` and the algorithm's
  verification reports.

The Challenge imports canonical theorem-free local definitions. Its
intentional placeholders are separate from the proof library and Solution,
which contain no admitted proofs or custom axioms. The configured permitted
standard axioms are `propext`, `Classical.choice` and `Quot.sound`; the actual
axiom audit remains pending.

## Build and compare when compilation is requested

From the extracted question directory:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python scripts/check_statements.py
lake env lake comparator --config=palomar/SuccinctGDL/comparator.json --json
```

The supplied toolchain and manifest pin the dependencies. Do not change the
Challenge's statement to make a Solution pass; update the manuscript and
all aligned targets together if review changes a mathematical claim.

## Archive integrity

From this directory, `sha256sum -c submission.sha256` checks the download.
After extraction, `sha256sum -c manifest.sha256` checks every archived source
and paper. The archive excludes caches and build products. To regenerate
it after changes, run from the repository root:

```sh
python scripts/package_gdl_drafts.py wu2011.1-succinct-reconciliation-enumeration
```

Re-run the relevant source and computational checks and refresh their
receipts before regenerating an archive.
