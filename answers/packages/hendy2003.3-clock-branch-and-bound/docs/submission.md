# Palomar submission package

The complete deliverable is the `hendy2003.3-clock-branch-and-bound` directory, using the layout of `fischer2025-perfect.3-fixing-taxon-extremum`.

**Result status: Claimed.** The algorithm answers the general clock branch-and-bound request with arbitrary positive absolute or multiplicative likelihood accuracy, completion-class pruning and finite-positive incumbents.

**Formal verification status: finite targets kernel-checked.** The pinned build, all 59 target audits, both Comparator kernels and a complete 445-declaration axiom audit pass. Exact maximizing topology, exact optimizer attainment and external acceptance are outside the stated result.

## Included

- `docs/paper.pdf` and `docs/paper.tex`.
- `lean/lean-toolchain`, `lean/lakefile.toml` and a pinned dependency manifest.
- Eight `lean/ClockSearch/` modules, including checked proofs.
- Eight standalone reused `lean/CherryBounds/` modules, with provenance documented.
- `lean/palomar/ClockSearch/Challenge.lean`, importing only Mathlib and copying shared definitions exactly.
- Matching `Solution.lean`, strict `comparator.json` and v0.4 `formalization.yaml`.
- `lean/scripts/Audit.lean` and source synchronization scripts.
- Exact rational CLI, examples, independent checks, theorem map, literature screen and verification record.

There are **59 exact statement targets**. The Solution provides complete proof bodies; the Challenge intentionally leaves its 59 obligations open. The comparator permits only `propext`, `Quot.sound` and `Classical.choice`; Both the Lean and NanoDa kernels accept the solution.

## Source and reference checks

```sh
python3 checks/verify.py
python3 checks/source_audit.py
python3 lean/scripts/sync_challenge_defs.py --check
```

The metadata passed the official v0.4 JSON schema. Source checks establish literal definition/header correspondence and absence of implementation proof holes, not elaboration or kernel acceptance.

The main finite-clock target takes a finite chart family and proves a concrete finite dyadic approximation theorem. Graph insertion/ranking coverage and the queue invariant are separate mathematical arguments with finite executable checks. The package does not describe the Python program as extracted or kernel verified.

## Reproduce the kernel checks

From `lean/`, run `lake build`, `lake env lean scripts/Audit.lean`, `lake env lean scripts/FullAudit.lean` and `lake env lake comparator --config=palomar/ClockSearch/comparator.json` with the pinned dependencies. These checks have completed successfully. The separate source and reference programs do not invoke Lean.

The coordinator prepares `submission.zip` from the question directory, preserving its root and paths while excluding transient TeX output, bytecode caches and render images. No external Palomar upload, account action or message to a third party is part of this work.
