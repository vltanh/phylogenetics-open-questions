# Palomar preparation

**Claimed mathematical result; source-reviewed, uncompiled Lean draft.** The package is prepared for submission review. It has not been submitted to or accepted by Palomar.

This directory follows `fischer2025-perfect.3-fixing-taxon-extremum`: paper under `docs/`, proof library under `lean/LeafVariance/`, independent Challenge and matching Solution under `lean/palomar/LeafVariance/`, pinned dependencies, strict Comparator configuration, official-schema metadata, and a deterministic archive.

## Submission inputs

The Lean project root is `lean/`. The principal target declarations are:

- `LeafVarianceChallenge.yule_mean_closed` and `.yule_variance_closed`.
- `LeafVarianceChallenge.pda_actual_mean_closed` and `.pda_actual_variance_closed`.

The other 20 targets cover actual-tree histories and normalization, exhaustive duplicate-free plane-tree support, grafting, finite coefficient algebra, and the actual nine-moment identification. `lean/palomar/LeafVariance/formalization.yaml` gives the full map.

The independent Challenge contains 24 intentional theorem holes and 91 exact primitive definitions. It imports only Mathlib. No definition depends on a proof-library theorem, and no definition contains an admission. The Solution and proof library have zero admissions and zero custom axioms. The standard permitted axioms are `propext`, `Quot.sound`, and `Classical.choice`.

The known labelled-PDA/ordered-tree shape-law identification is a paper-level representation argument, not a separately formalized labelled probability model. See [VERIFICATION.md](VERIFICATION.md) for the precise boundary.

## Reproduce source checks and the bundle

```sh
python3 -m pip install -r checks/requirements-validation.txt
python3 checks/verify.py
python3 checks/verify_pda_tables.py
python3 checks/verify_yule_certificates.py
python3 checks/package.py
```

After the paper PDF and all other files are final:

```sh
python3 checks/package.py --archive
```

The script synchronizes the independent interfaces, compares all target signatures and primitive definitions, checks for proof dependencies and admissions, validates official v0.4 metadata, and writes `submission.zip`, `MANIFEST.sha256`, and `submission.sha256`. ZIP entries use sorted names, fixed timestamps, and fixed permissions. Every archived file is checked against the manifest. These commands do not invoke Lean.

## Downstream Lean validation

These steps are provided for the recipient and **were not executed during preparation**:

```sh
cd lean
lake exe cache get
lake build
lake env lean palomar/LeafVariance/Solution.lean
cd ..
python3 checks/audit_axioms.py
```

The [official Lake Comparator](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/#lake-cli-comparator) can then check a clean copy of the package using:

```sh
cd lean
lake comparator --config=palomar/LeafVariance/comparator.json --json
```

The configuration enables NanoDa and fixes every definition (`definition_names: []`). Resolve any elaboration/API mismatch before claiming kernel verification. Retain the downstream build, axiom, and Comparator reports with any actual submission.

Lean is pinned to `leanprover/lean4:v4.37.0-rc1`. Mathlib is pinned by `lake-manifest.json` to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, with the dependency commits preserved from the reference layout. The official v0.4 metadata schema is bundled at `lean/palomar/formalization.schema.json`. The exact Python versions used for optional symbolic/schema validation are recorded in `checks/requirements-validation.txt`.
