# Palomar submission package

**Catalogue status: Partial. Scoped result: Claimed.**
The sources, independent statement challenge, metadata and manuscript are prepared
for submission review. Lean elaboration, kernel verification, Comparator and NanoDa
have **not** been run; they are remaining validation steps, not completed checks.
No external submission or acceptance is claimed.

## Entry points

- Project path in the repository: `fan2020-statistically.2-block-indel-identifiability/lean`.
- Independent challenge: `palomar/BlockIndel/Challenge.lean` (imports only Mathlib).
- Supplied solution: `palomar/BlockIndel/Solution.lean`.
- Comparator configuration: `palomar/BlockIndel/comparator.json`.
- Registry metadata: `palomar/BlockIndel/formalization.yaml`.
- The vendored `formalization.schema.json` is the official v0.4 schema, retrieved
  from `mathlib-initiative/formalization.yaml`.
- Paper: `docs/paper.pdf` and `docs/paper.tex`.
- Source-to-paper scope and background boundaries: `COVERAGE.md`.

## Checks available without compiling Lean

From this question directory:

```sh
python checks/verify.py
python lean/scripts/sync_submission.py --check
python checks/verify_package.py
python checks/build_bundle.py
sha256sum -c submission.sha256
```

The numerical/exact checker tests independent finite instances. The package checker
validates metadata, pins, copied target headers and absence of admissions in the
proof development. These checks do not establish that Lean elaborates the scripts.
The archive builder checks every archived byte against the manifest and local source.
Dependencies for the package checker: Python 3.11+, PyYAML and jsonschema.
See the checker file or README for its mathematical-check dependencies.

## Remaining formal validation commands

These commands are provided for subsequent validation and were not executed in this work:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/BlockIndel/comparator.json
```

Lean is pinned to `v4.37.0-rc1`; the dependency manifest pins Mathlib to
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The independent Challenge intentionally
contains one placeholder per target. The supplied Solution and source library contain
no such placeholders. Comparator permits only `propext`, `Quot.sound` and
`Classical.choice`; this is a configured policy, not a claim that an axiom audit ran.

## Archive contents

`submission.zip` contains the complete question directory, excluding temporary build
products, itself and its external checksum. `MANIFEST.json` records path, byte size and
SHA-256 for each deliverable; `submission.sha256` records the archive hash. Regenerate
the archive after modifying any source or report. The bundle is a prepared research
submission package, not a Palomar receipt.
