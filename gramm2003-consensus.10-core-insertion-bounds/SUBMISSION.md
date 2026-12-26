# Palomar submission package

Status: **Partial; source-reviewed Lean draft, uncompiled**.

The review branch adds only this question directory. The separate `palomar/quartet-core-bounds-20261129` branch contains a scoped snapshot with this directory and the repository's root Apache-2.0 `LICENSE`. Use the immutable commit in `PALOMAR_SUBMISSION.json`, not the review branch: current Palomar checks every Lean file in the submitted repository snapshot, including unrelated files.

## Submission fields

- Repository: `vltanh/phylogenetics-open-questions`
- Commit: exact 40-character `source_commit` in `PALOMAR_SUBMISSION.json`
- Project: `gramm2003-consensus.10-core-insertion-bounds/lean`
- Comparator: `gramm2003-consensus.10-core-insertion-bounds/lean/palomar/CoreBounds/comparator.json`
- Metadata: `gramm2003-consensus.10-core-insertion-bounds/lean/palomar/CoreBounds/formalization.yaml`

`submission/source.zip` contains the same scoped source files, including the PDF and root license. `submission/manifest.sha256` records every uncompressed file; `source.zip.sha256` records the archive. The descriptor and submission-output directory are excluded from the snapshot to avoid self-referential hashes. These files prepare a submission; no external submission has been made.

## Checks before submission

From the selected project directory, run the proof-library build and `lake env lean scripts/Audit.lean`, then the pinned official Palomar Comparator workflow using the supplied configuration. Challenge holes are intentional; the Solution and proof library contain no deliberate admissions. The Comparator configuration enables NanoDa and permits only `propext`, `Classical.choice`, and `Quot.sound`.

The packaged source audits check matching statement headers, copied canonical definitions, module headers, size limits, proof-hole absence outside the Challenge, and metadata schema shape. They do not establish elaboration, kernel acceptance, or a successful axiom/comparator run. The exact mathematical and representation boundaries are in `CORRESPONDENCE.md`.

Reference layout: `fischer2025-perfect.3-fixing-taxon-extremum`. Submission requirements checked against the current official [Palomar contributing guide](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md); Lean and Mathlib pins follow the reference layout.
