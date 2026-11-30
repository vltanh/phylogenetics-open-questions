# Palomar submission package

The complete deliverable is the `hendy2003.3-clock-branch-and-bound` directory, using the layout of `fischer2025-perfect.3-fixing-taxon-extremum`.

**Result status: Claimed.** The algorithm answers the general clock branch-and-bound request with arbitrary positive absolute or multiplicative likelihood accuracy, completion-class pruning and finite-positive incumbents.

**Formal verification status: source-reviewed and uncompiled.** This is separate from the result claim. No kernel-verified result, exact maximizing topology, exact optimizer attainment or external acceptance is asserted.

## Included

- `docs/paper.pdf` and `docs/paper.tex`.
- `lean/lean-toolchain`, `lean/lakefile.toml` and a pinned dependency manifest.
- Eight `lean/ClockSearch/` modules, including complete proof drafts.
- Eight standalone reused `lean/CherryBounds/` modules, with provenance documented.
- `lean/palomar/ClockSearch/Challenge.lean`, importing only Mathlib and copying shared definitions exactly.
- Matching `Solution.lean`, strict `comparator.json` and v0.4 `formalization.yaml`.
- `lean/scripts/Audit.lean` and source synchronization scripts.
- Exact rational CLI, examples, independent checks, theorem map, literature screen and verification record.

There are **59 exact statement targets**. The Solution provides complete proof bodies; the Challenge intentionally leaves its 59 obligations open. The comparator permits only `propext`, `Quot.sound` and `Classical.choice`; NanoDa is enabled for a later verification run.

## Checks completed without Lean

```sh
python3 checks/verify.py
python3 checks/source_audit.py
python3 lean/scripts/sync_challenge_defs.py --check
```

The metadata passed the official v0.4 JSON schema. Source checks establish literal definition/header correspondence and absence of implementation proof holes, not elaboration or kernel acceptance.

The main finite-clock target takes a finite chart family and proves a concrete finite dyadic approximation theorem. Graph insertion/ranking coverage and the queue invariant are separate mathematical arguments with finite executable checks. The package does not describe the Python program as extracted or kernel verified.

## Later validation

After submission to a workflow accepting an explicitly uncompiled draft, prepare/build the project from `lean/` and run the standard audit and Comparator workflow with `palomar/ClockSearch/comparator.json`. Resolve any elaboration or API issue before changing the formal verification status. The saved `Audit.lean` prints axioms for each Solution theorem after a successful build.

The coordinator prepares `submission.zip` from the question directory, preserving its root and paths while excluding transient TeX output, bytecode caches and render images. No external Palomar upload, account action or message to a third party is part of this work.
