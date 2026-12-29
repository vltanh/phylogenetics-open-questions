# Palomar submission bundle

Question: `wilkinson2007.6`. Project: `TripletStar`.

[Download the complete bundle](submission.zip). It contains this directory,
its paper and sources, independent checks, pinned Lean project, and the
repository license. The archive preserves the repository directory layout.

## Entry points

- Project path after extraction: `wilkinson2007.6-triplet-strict-consensus/lean`.
- Statement file: `palomar/TripletStar/Challenge.lean`.
- Proof file: `palomar/TripletStar/Solution.lean`.
- Comparator configuration: `palomar/TripletStar/comparator.json`.
- Registry metadata: `palomar/TripletStar/formalization.yaml`.
- Manuscript: `../docs/paper.pdf`, with `../docs/paper.tex` as source.

There are **18 target statements**. Challenge imports the shared theorem-free
model; Solution supplies matching proof scripts from the proof library.
Only Challenge contains intentional proof placeholders.

## Review state

The pinned Lake build and elaborated axiom audit passed. Comparator accepted all 18 targets in both the Lean and NanoDa kernels. Exact independent computations, static package checks, and v0.4 metadata validation also passed.

The source manifest records the reviewed file hashes. Palomar submission is pending.

## Validation commands

From this directory, run `python3 lean/scripts/check_alignment.py` for the source
checks. From `lean/`, run the Lean and Palomar checks.

```sh
lake update
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/TripletStar/comparator.json
```

The project pins both Lean and Mathlib.
