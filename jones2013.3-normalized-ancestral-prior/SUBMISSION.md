# Palomar handoff

This is a **Partial research result with a source-reviewed, uncompiled Lean
draft**. It has not been submitted to or accepted by Palomar. The archive contains
all manuscript, formalization, comparator, provenance, and check sources required
for review. Compiler and comparator execution remain explicitly unperformed.

## Environment and layout

- Lean: `leanprover/lean4:v4.37.0-rc1`.
- Mathlib: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, pinned by `lean/lake-manifest.json`.
- Primary source: `lean/AlloppPrior/Main.lean` and its imports.
- Challenge: `AlloppPrior.Challenge`, namespace `AlloppPriorChallenge`.
- Independent solution: `AlloppPrior.Solution`, same namespace in a separate environment.
- Comparator: `lean/palomar/AlloppPrior/comparator.json`.
- Metadata: `lean/palomar/AlloppPrior/formalization.yaml`, schema version `v0.4`.

Both Palomar modules carry the complete theorem-free definitions. The Challenge
has deliberate theorem placeholders. The Solution carries the full proof source
and imports only Mathlib, not the Challenge or answer library. The synchronization
script reconstructs both from reviewed source and byte-compares their shared
definitions, theorem signatures, and proof bodies. This prevents packaging drift;
it is not a Lean elaboration check.

## Checks that were run

From the question directory:

```sh
python checks/verify.py
python lean/scripts/sync_and_audit.py
python lean/scripts/sync_and_audit.py --schema /path/to/v0.4.schema.json
python checks/package.py
```

The schema-validation invocation requires PyYAML and jsonschema. The official
schema is at
<https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/v0.4.schema.json>.
The saved results are `checks/verification.json` and `checks/source_audit.json`.
The PDF was generated with two `pdflatex` runs and visually reviewed after rendering.

The deterministic archive excludes caches, compiler outputs, LaTeX auxiliaries,
and the archive itself. `submission/MANIFEST.sha256` covers each payload file;
`submission/SHA256SUMS` hashes the complete archive. The packaging command checks
every archived payload against the working copy.

## Optional future formal verification

These commands are provided for handoff and **were not run in this task**:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lean scripts/AuditSolution.lean
```

Run the Palomar Comparator on the supplied configuration using its supported
installation and CLI. The configuration requests independent theorem-type
comparison and Nanoda checking. The whitelist `propext`, `Quot.sound`, and
`Classical.choice` is an anticipated permitted set, not a report of measured axiom
dependencies. No actual dependency list is claimed until the audits run.

If elaboration reveals syntax or Mathlib API errors, fix the library first and
regenerate with `python lean/scripts/sync_and_audit.py --write`; then rerun static
checks, proof checks, and archive generation. Update metadata only to reflect
verification actually completed.

## Research gate

The full-text May–Rothfels 2026 preprint remains a literature-review gap. Graph
decoder refinement and external software equivalence are outside the mechanized
claim. A future complete claim needs the additional model/implementation work
listed in the paper. This package should retain the `Partial` label through the
present handoff.
