# Palomar submission package

**Question:** `burleigh2006.5`. **Status:** Claimed (answered in literature).

`submission.zip` contains the complete question directory and a SHA-256 manifest.
Use `burleigh2006.5-heterogeneous-bootstrap/lean` as the Lean project directory.
The package follows `fischer2025-perfect.3-fixing-taxon-extremum`; it does not
constitute an external submission or a kernel-certified result.

## Inputs

- Toolchain: `leanprover/lean4:v4.37.0-rc1`.
- Mathlib: `v4.37.0-rc1`, revision
  `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, with the reference dependency manifest.
- Paper: `docs/paper.pdf`; editable source: `docs/paper.tex`.
- Challenge: `lean/palomar/HeterogeneousBootstrap/Challenge.lean`.
- Solution: `lean/palomar/HeterogeneousBootstrap/Solution.lean`.
- Comparator: `lean/palomar/HeterogeneousBootstrap/comparator.json`.
- Metadata: `lean/palomar/HeterogeneousBootstrap/formalization.yaml`.

The independent Challenge contains exactly thirteen intentional proof holes.
The implementation and Solution contain no admissions. Challenge and Solution
are separate comparator inputs and must not be imported together. All twelve
definitions and all thirteen theorem types are literal synchronized copies of
the implementation sources, in an independent namespace.

## Completed local checks

From the question directory:

```sh
python checks/verify.py
python lean/scripts/sync_targets.py --check
python checks/package.py --check
```

The exact mathematics and calculator checks use Python's standard library.
The package checker additionally uses `PyYAML` and `jsonschema`, validates against
the bundled official v0.4 schema, compares the metadata target list with the
Comparator target list, and verifies every archive byte. Running it without
`--check` regenerates the manifest and deterministic archive from the current
files. The archive is deterministic for these files and the compression runtime;
the PDF's creation metadata is not asserted to be reproducible across TeX runs.

## Future formal replay

From `lean/`, a reviewer with the pinned toolchain can run:

```sh
lake build
lake env lean scripts/Audit.lean
```

Then pass the Challenge, Solution, and comparator configuration to the Palomar
Comparator workflow with NanoDa enabled. The prospective audit imports every
local proof module with proof bodies visible, checks every local declaration and
Solution, and rejects axioms beyond `propext`, `Classical.choice`, and `Quot.sound`.

**These formal commands were not run.** Compilation, kernel checking, axiom
collection, Comparator, NanoDa, and external submission remain to be performed.
The task requested an uncompiled proof draft. Source review and exact finite
checks are reported separately in `VERIFICATION.md`.
