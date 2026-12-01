# Palomar handoff

The pinned Lean build passed. All 8 Solution targets passed the axiom audit. The notes below describe the checks at initial draft preparation.
**Catalogue status: Claimed, by deduction from published work.**
**Formal status: complete source-reviewed proof drafts, uncompiled.**

- Repository: `vltanh/phylogenetics-open-questions`.
- Project: `francis2018-identifiability.4-converse-domain/lean`.
- Configuration: `palomar/ConverseDomain/comparator.json`.
- Metadata: `palomar/ConverseDomain/formalization.yaml` (official v0.4 schema).
- Challenge: `ConverseDomain.Challenge`, eight intentionally unproved targets.
- Supplied solution: `ConverseDomain.Solution`, eight matching complete proof scripts.
- Toolchain: Lean `v4.37.0-rc1`; Mathlib commit
  `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`; all dependencies in `lake-manifest.json`.

The archive `submission.zip` contains the complete project, manuscript, source audit,
independent exact checks, metadata, and per-file SHA-256 manifest. Its checksum is in
`submission.zip.sha256`. Rebuild with `python checks/package.py` after rendering the PDF.
The archive timestamps and file order are deterministic.

The submission targets prove the local parent-choice criterion and finite-state word
reindexing. The published tree-child graph-reconstruction theorem remains explicit background
in the paper-level converse deduction. The package does not pretend to formalize that entire
published theorem. `docs/COVERAGE.md` identifies every boundary.

Before external acceptance, a reviewer must replay Lean compilation, the transitive audit,
and Comparator/NanoDa. These were not run in this task. No external submission or acceptance
has been made. Record the immutable Git commit and archive checksum from the resulting PR
when making an eventual submission.
