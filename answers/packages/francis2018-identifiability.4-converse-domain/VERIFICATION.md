# Verification record

The pinned Lean build passed. All 8 Solution targets passed the axiom audit. The notes below describe the checks at initial draft preparation.
## Completed

- Primary-source definition and quantifier audit of Francis–Moulton (2018), Sections 2–7.
- Independent coordinating-agent mathematical and Lean-source review of the local criterion.
- Exact enumeration of **166** topologically labelled binary rooted DAGs with 3–7 vertices,
  checking all **463** switchings against the actual undirected-degree definition of an
  unpruned `X`-tree. All classifications agree.
- **94** explicit bad-switching certificates checked against actual original graphs.
- **20** actual network relabelings, including **12** networks with reticulations:
  **276** exact site-law entries and **22,552** finite-word probabilities checked. Site laws
  are obtained from vertex-state assignment sums; word laws are checked against independent
  hidden-path sums. Arithmetic is exact rational arithmetic.
- Eight exact library/Challenge/Solution target-header matches and canonical definitions.
- Static scans found no proof admissions, new axioms, unsafe implementations or `native_decide`
  in the proof library or Solution. Challenge holes are intentionally separate.
- Official `formalization.yaml` v0.4 schema validation passed.
- The four-page PDF compiled without warnings, undefined references or overfull boxes.
  All four rendered pages were visually inspected for clipping, legibility and page breaks.
- The deterministic submission archive was regenerated, its SHA-256 recorded, and every
  archived file compared byte-for-byte with the packaged source. `SHA256SUMS` records the
  digest of every payload file; `submission.zip.sha256` records the archive digest.

The reproducible checks are `python checks/verify.py`,
`python lean/scripts/sync_targets.py --check`, `python lean/scripts/source_audit.py`,
and `python checks/package.py`, run from this directory. The packaging script reruns all
three source/numerical checks and the official metadata-schema validation.

## Not performed

Lean elaboration/compilation, kernel replay, executed transitive axiom inspection, Palomar
Comparator, NanoDa, external submission, acceptance, original-author endorsement and human
peer review were not performed. The source audit does not substitute for a kernel check.

The generic graph-to-tree interpretation and the published graph-reconstruction theorem are
explicitly outside the Lean targets; see `docs/COVERAGE.md`.
