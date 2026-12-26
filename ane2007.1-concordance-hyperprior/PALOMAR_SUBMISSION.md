# Palomar submission package

`submission.zip` contains this complete question directory, including the draft
paper, pinned Lean project, standalone challenge and solution, metadata, source
checks, and concentration-step implementation. It follows the repository's
`fischer2025-perfect.3-fixing-taxon-extremum` layout.

## Submission entry points

After extraction, use `ane2007.1-concordance-hyperprior/lean/` as the project root.

| Item | Path relative to the project root |
|---|---|
| Challenge | `palomar/ConcordanceAlpha/Challenge.lean` |
| Solution | `palomar/ConcordanceAlpha/Solution.lean` |
| Comparator configuration | `palomar/ConcordanceAlpha/comparator.json` |
| Formalization metadata | `palomar/ConcordanceAlpha/formalization.yaml` |
| Axiom-audit script | `scripts/Audit.lean` |

The comparator lists 15 theorem targets. Challenge and Solution carry identical
definitions and theorem statements; the Challenge has intentional specification
holes, while the Solution and proof library have no proof placeholders. Standard
axioms are permitted by the configuration; their actual kernel dependencies have
not been audited.

## Checks completed

Source review, independent mathematical review, exact finite checks, standalone
definition/signature synchronization, and metadata schema validation have been
performed. `checks/integration-report.json`, `VERIFICATION.md`, and
`THEOREM_MAP.md` record their scope. These checks do not establish successful Lean
elaboration.

Lean compilation, kernel checking, Comparator, and NanoDa have **not** been run.
The package has **not** been submitted to Palomar. After installing the pinned
toolchain, the ordinary project validation commands are:

```bash
cd lean
lake build
lake env lean scripts/Audit.lean
```

Run the Palomar comparator using the supplied configuration according to its
installed version.

## Reproduce the source checks and archive

From this question directory:

```bash
python -m pip install -r checks/requirements.txt
python checks/verify.py
python lean/scripts/sync_challenge_defs.py --check
python checks/package.py --schema /path/to/formalization-metadata-schema/schema/v0.4.schema.json
sha256sum -c checks/SHA256SUMS
sha256sum -c submission.zip.sha256
```

The schema is published in
[formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml).
Omitting `--schema` runs the other source checks and records schema validation as
not requested. The archive generator fixes ZIP entry timestamps and stores a
manifest of SHA-256 hashes. Exact archive reproduction also requires the same
input PDF; PDF regeneration can change its metadata.
