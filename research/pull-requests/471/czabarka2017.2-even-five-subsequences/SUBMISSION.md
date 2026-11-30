# Palomar submission checklist — Partial

The project is a **source-reviewed, uncompiled Lean draft**, not a successful Palomar submission. It follows the one-question-directory layout of `fischer2025-perfect.3-fixing-taxon-extremum`, adapted for the finite even-tree problem.

* Toolchain: `leanprover/lean4:v4.37.0-rc1`; Mathlib pinned to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` in `lakefile.toml`.
* Challenge: `lean/palomar/EvenFive/Challenge.lean`, imports only Mathlib and includes independent primitive definitions. Its intentional `sorry` holes are exactly the targets.
* Solution: `lean/palomar/EvenFive/Solution.lean`, imports the substantive `EvenFive.Main` and delegates to its stated theorems; the proof library and Solution have no intentional holes or new axioms.
* Comparator: `lean/palomar/EvenFive/comparator.json`; metadata: `lean/palomar/EvenFive/formalization.yaml` (v0.4).

## Checks actually done

Run `python3 checks/verify.py`, `python3 lean/scripts/sync.py --check` and `python3 lean/scripts/check_source.py`. These are exact finite and **source-only** checks; none starts Lean.

## Required validation before external submission

1. Install Lean toolchain and Mathlib at the listed revisions; run `lake exe cache get`, `lake build` inside `lean/`. Repair any elaboration issues, preserving the precise theorem signatures.
2. Execute `lake env lean scripts/Audit.lean`; inspect the actual axioms. Run Comparator with the included config and inspect all targets.
3. Independently prove within Lean that the rational recurrence counts genuine induced leaf subsets, and decide whether to add a formal quotient by unordered child swaps. These are explicit scope improvements, not silently claimed as established.
4. Re-run all checks and rebuild any submission archive from the final validated source. External Palomar submission and acceptance are not claimed.

The five-page paper and full project are also packaged locally as `submission.zip`; this archive is a draft for review and is **not evidence of passed Lean validation**.
