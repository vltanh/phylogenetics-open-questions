# Palomar preparation

**Claimed mathematical result with 25 locally kernel-checked Lean targets.**

Project directory: `lean/`. The package follows `fischer2025-perfect.3-fixing-taxon-extremum`: paper under `docs/`, proof library under `lean/LeastSymmetry/`, independent Challenge and matching Solution under `lean/palomar/LeastSymmetry/`, pinned dependencies, Comparator configuration, and official-schema metadata.

The independent Challenge contains **25 intentional target holes** and an independent snapshot of definitions. The proof library and Solution have **zero admissions and zero custom axioms**. The permitted standard axioms are `propext`, `Quot.sound`, and `Classical.choice`.

## Checks already run

```sh
python3 checks/verify.py
python3 checks/package.py
```

The latter regenerates synchronized interfaces, validates official v0.4 metadata, scans source, and creates `submission.zip`, `MANIFEST.sha256`, and `submission.sha256`. Archives use fixed timestamps and sorted entries. It does not invoke Lean.

## Reproduce the Lean checks

```sh
cd lean
lake exe cache get
lake build
lake env lean palomar/LeastSymmetry/Solution.lean
cd ..
python3 checks/audit_axioms.py
```

The pinned build and executable axiom audit passed using a cache matching the dependency lock. Local Comparator replayed all 25 targets with the default Lean kernel. The local run used a temporary copy of the included `comparator.json` with NanoDa disabled because it was unavailable. The included configuration enables NanoDa.

Lean is pinned to `leanprover/lean4:v4.37.0-rc1`; Mathlib is pinned through `lake-manifest.json` to commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, with dependency commits preserved from the reference package. The official v0.4 schema is copied into `lean/palomar/formalization.schema.json` for local validation.

The graph-to-published-root-grammar correspondence, classical automorphism identity, sparse split complexity, and Python execution/cost model are disclosed in `VERIFICATION.md`. No hidden definition or axiom encodes the new minimum-symmetry conclusion.
