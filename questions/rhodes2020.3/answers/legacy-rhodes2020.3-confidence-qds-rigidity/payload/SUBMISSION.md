# Palomar submission bundle

Question: `rhodes2020.3`. Project: `ConfidenceQDS`.

[Download the complete bundle](submission.zip). It contains this directory,
its paper and sources, independent checks, pinned Lean project, and the
repository license. The archive preserves the repository directory layout.

## Entry points

- Project path after extraction: `rhodes2020.3-confidence-qds-rigidity/lean`.
- Statement file: `palomar/ConfidenceQDS/Challenge.lean`.
- Proof file: `palomar/ConfidenceQDS/Solution.lean`.
- Comparator configuration: `palomar/ConfidenceQDS/comparator.json`.
- Registry metadata: `palomar/ConfidenceQDS/formalization.yaml`.
- Manuscript: `../docs/paper.pdf`, with `../docs/paper.tex` as source.

There are **13 target statements**. Challenge imports the shared theorem-free
model; Solution supplies matching proof scripts from the proof library.
Only Challenge contains intentional proof placeholders.

## Review state

The pinned Lake build and elaborated axiom audit passed. Comparator accepted all 13 targets in both the Lean and NanoDa kernels. Exact independent computations, static package checks, and v0.4 metadata validation also passed.

The source manifest records the reviewed file hashes. Palomar submission is pending.

## Validation commands

From this directory, run `python3 lean/scripts/check_sources.py` for the source
checks. From `lean/`, run the Lean and Palomar checks.

```sh
lake update
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/ConfidenceQDS/comparator.json
```

The project pins both Lean and Mathlib.
