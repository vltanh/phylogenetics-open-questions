# Palomar submission package

**Result status: Partial. Validation status: source-reviewed and uncompiled. Not submitted externally.**

The directory follows the requested `fischer2025-perfect.3-fixing-taxon-extremum` structure: `docs/`, a pinned standalone Lean project, independent Challenge/Solution modules under `lean/palomar/`, schema-valid metadata, Comparator configuration, an axiom-inspection script, and independent checks. `submission.zip` contains this complete package; `manifest.json` records every payload SHA-256.

## Entry points

- Project: `lean/lakefile.toml`.
- Toolchain: `leanprover/lean4:v4.37.0-rc1`.
- Dependency lock: `lean/lake-manifest.json`; Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
- Challenge: `lean/palomar/SupertreeRate/Challenge.lean` (25 intentional holes; only Mathlib imported).
- Solution: `lean/palomar/SupertreeRate/Solution.lean` (no source admissions).
- Comparator: `lean/palomar/SupertreeRate/comparator.json`.
- Metadata: `lean/palomar/SupertreeRate/formalization.yaml`.
- Manuscript: `docs/paper.pdf`.

The Challenge and Solution are alternatives for the same namespace and must be checked in their separate module environments. Do not import both into one Lean file. The comparator's standard permitted-axiom policy is `propext`, `Quot.sound`, and `Classical.choice`; NanoDa is enabled in the configuration but has not run.

## Validation already completed

`checks/verify.py`, source alignment, static proof/definition audits, official v0.4 metadata validation, PDF inspection, and archive hash checks. Python 3.10+ suffices for the checker and packaging; metadata validation uses `PyYAML` and `jsonschema`.

## Remaining validation before a verified submission claim

The user requested a draft without compilation. Consequently these commands are supplied for the receiving reviewer and have **not** been executed:

```bash
cd lean
lake build SupertreeRate Palomar
lake env lean scripts/Audit.lean
```

Then run the official Lean Comparator workflow with the included JSON configuration and review its NanoDa result. Resolve any elaboration or API errors, recheck the paper/statement alignment, and regenerate the package if files change. The static draft must not be represented as kernel accepted before these steps succeed.

The paper's all-topology BHV rate and minimax application also require specialist review of the stated geometric/statistical background instantiations. The formalization is the generic analytic and probabilistic core described in `ALIGNMENT.md`; it does not build the full BHV graph quotient or hide those application steps as axioms.

No external Palomar record, upload identifier, acceptance, source-author endorsement, or human review exists for this package.
