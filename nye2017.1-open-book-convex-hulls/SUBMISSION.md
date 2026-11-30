# Palomar handoff: Partial orthant-space and open-book hull result

The complete package follows `fischer2025-perfect.3-fixing-taxon-extremum`: manuscript in `docs/`, pinned Lean project in `lean/`, independent Challenge/Solution and v0.4 metadata in `lean/palomar/OpenBookHull/`, and exact checks in `checks/`.

**Status:** prepared for submission as a **Partial, uncompiled proof draft**. It has not been submitted to Palomar or accepted by a proof checker. The user requested a draft without requiring compilation; the commands below are pending validation steps, not completed checks.

## Required files

- `docs/paper.pdf` and `docs/paper.tex`
- `lean/lean-toolchain`, `lean/lakefile.toml`, `lean/lake-manifest.json`
- `lean/OpenBookHull/{Defs,OrthantDefs,Hull,Affine,Projection,Orthant}.lean`
- `lean/palomar/OpenBookHull/{Challenge,Solution}.lean`
- `lean/palomar/OpenBookHull/comparator.json`
- `lean/palomar/OpenBookHull/formalization.yaml`
- `lean/scripts/Audit.lean`, `lean/scripts/sync_palomar.py`
- `docs/PROOF_MAP.md`, `docs/SOURCE_AUDIT.md`, and the exact rational checks

The manuscript and metadata disclose the metric/BHV interfaces, the local geometric seed conditions for the formal affine-network theorem, and all validation limits. The two-dimensional antecedents are explicitly credited. Do not describe this as a solution of the full BHV convex-hull question.

## Completed reproducibility checks

Run from the question directory:

```sh
python3 checks/verify_orthants.py
python3 checks/verify.py
python3 checks/check_sources.py
python3 lean/scripts/sync_palomar.py --check
```

`check_sources.py` uses PyYAML and jsonschema for metadata validation; the rational mathematics checks use only Python's standard library. A bundled copy of the official v0.4 schema makes metadata validation reproducible. Source hashes are recorded in `checks/SHA256SUMS`.

## Pending Lean and Comparator validation

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
```

The toolchain is `leanprover/lean4:v4.37.0-rc1`; Mathlib is pinned to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Run the separately installed [Lean Comparator](https://github.com/leanprover/comparator) with `palomar/OpenBookHull/comparator.json` in the project environment, according to that tool's installed version. No unverified command-line flags are prescribed here. Its configuration requests NanoDa checking and permits only Lean's three standard axioms.

Expected result: 29 independent target comparisons, no custom axioms or proof holes in the Solution, and no mismatch between Challenge and Solution definitions. Any elaboration or comparison failure must be repaired and reported before describing the draft as kernel verified.

## Archive

`python3 checks/package.py` regenerates `submission.zip` with fixed archive timestamps and `checks/SHA256SUMS`. The archive contains exactly this question's deliverables and excludes build products, caches, the archive itself, and checksum self-reference. It does not contain a copied Mathlib checkout. Running the script does not upload or submit anything.
