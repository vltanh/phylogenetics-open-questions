# Palomar submission bundle

Question: `allman2013.2`. Project: `TransversalSTAR`.

[Download the complete bundle](submission.zip). It contains this directory,
its paper and sources, independent checks, pinned Lean project, and the
repository license. The archive preserves the repository directory layout.

## Entry points

- Project path after extraction: `allman2013.2-transversal-star/lean`.
- Statement file: `palomar/TransversalSTAR/Challenge.lean`.
- Proof file: `palomar/TransversalSTAR/Solution.lean`.
- Comparator configuration: `palomar/TransversalSTAR/comparator.json`.
- Registry metadata: `palomar/TransversalSTAR/formalization.yaml`.
- Manuscript: `../docs/paper.pdf`, with `../docs/paper.tex` as source.

There are **8 target statements**. Challenge imports the shared theorem-free
model; Solution supplies matching proof scripts from the proof library.
Only Challenge contains intentional proof placeholders.

## Review state

This is a **source-reviewed, uncompiled research draft**. Exact independent
computations, Challenge/Solution statement comparisons, import/proof-token
checks, and v0.4 metadata validation passed. The paper records mathematical
assumptions and any external background. See `checks/source_review.json`
and the main README for the exact scope and reproduction commands.

Lean elaboration, kernel checking, executed axiom auditing, NanoDa, and
Comparator acceptance remain pending. No external submission or acceptance
is claimed. The source manifest identifies precisely the reviewed files;
it is an integrity record, not a proof certificate.

## Validation commands prepared for submission

From this directory, run `python3 lean/scripts/check_package.py` for the source
checks. From `lean/`, the remaining formal gates are:

```sh
lake update
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/TransversalSTAR/comparator.json
```

The toolchain and Mathlib version are pinned in the project. These commands
were prepared but were not run during this work. Comparator requires its
usual execution environment, including bubblewrap where applicable.
