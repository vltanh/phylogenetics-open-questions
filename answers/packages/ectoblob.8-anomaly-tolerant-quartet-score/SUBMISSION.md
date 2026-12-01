# Palomar submission handoff

**Project directory:** `ectoblob.8-anomaly-tolerant-quartet-score/lean`.

**Immutable revision:** use the commit published in the associated pull request.
The project is packaged for a later verifier run. No external Palomar
registration or verifier acceptance has taken place.

## Included files

- `palomar/AnomalyScore/Challenge.lean`: independent shared definitions and
  twelve theorem statements with intentional proof placeholders.
- `palomar/AnomalyScore/Solution.lean`: the same twelve theorem statements,
  proved by the admission-free source library.
- `palomar/AnomalyScore/comparator.json`: matching target list and permitted
  standard axioms, with NanoDa enabled for a future run.
- `palomar/AnomalyScore/formalization.yaml`: v0.4 metadata, source alignment,
  review status, authorship, and explicit formalization boundaries.
- `lakefile.toml`, `lake-manifest.json`, and `lean-toolchain`: pinned Lean and
  Mathlib dependencies.

## Completed review

The mathematical argument and Lean source were reviewed by agents. The source
alignment check verifies exact shared definitions, exact theorem headers in
Challenge, Solution, and the library, matching target lists, and no source
admissions in the library or Solution. Exact Python arithmetic checks cover
literal grafts, count-score identities, and an anomalous inference example.
These checks do not perform Lean elaboration or kernel verification.

## Pending formal verification

Lean compilation was deliberately omitted as requested. Before presenting
this package as kernel-verified or accepted, run from the project directory:

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/AnomalyScore/comparator.json
```

Resolve any elaboration or verifier issues and update the metadata with the
observed results. The permitted axiom list is a configuration, not an audit
result. The full NMSC process, the tree-metric representation theorem, the
permutation-counting correspondence with unordered CF tables, and probability
and concentration arguments remain outside the Lean targets. Their paper
arguments must retain that distinction when the submission is described.
