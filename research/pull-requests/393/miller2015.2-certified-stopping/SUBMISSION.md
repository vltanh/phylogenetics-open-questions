# Palomar submission package

**Prepared, not submitted.** The result is **Claimed**; Lean verification is **source review
only, uncompiled**. Human endorsement has not been sought. This layout follows the repository's
`fischer2025-perfect.3-fixing-taxon-extremum` reference.

## Files and project root

The Lean project root is `lean/`. It pins Lean `v4.37.0-rc1` and Mathlib commit
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8` through the copied, renamed lock manifest.

| Role | Path relative to this directory |
| --- | --- |
| Draft paper and LaTeX | `docs/paper.pdf`, `docs/paper.tex` |
| Canonical definitions and proofs | `lean/CertifiedStopping/` |
| Independent statement file | `lean/palomar/CertifiedStopping/Challenge.lean` |
| Independent proof replay | `lean/palomar/CertifiedStopping/Solution.lean` |
| Comparator configuration | `lean/palomar/CertifiedStopping/comparator.json` |
| Formalization metadata | `lean/formalization.yaml` |
| Prepared axiom audit | `lean/scripts/Audit.lean` |
| Statement/proof synchronization | `lean/scripts/sync_submission.py` |
| Reproduction and checking scripts | `checks/`, `src/` |
| Source manifest and archive | `SOURCE_MANIFEST.sha256`, `submission.zip` |

The Challenge and Solution independently import only Mathlib. The Challenge repeats the
actual shared definitions and has deliberate placeholders for 43 selected theorem targets.
The Solution is a complete textual replay of all canonical proof modules and imports neither
the Challenge nor the canonical project. No proof-development holes or new axiom declarations
are present. This source property is not a claim that Lean has elaborated the files.

## Executed preparation

Run from this question directory:

```sh
python checks/verify.py
python lean/scripts/sync_submission.py --check
python checks/package.py --check
```

The metadata validates against the official `formalization.yaml` v0.4 schema vendored in
`checks/formalization-v0.4.schema.json`. The archive contains the complete source project,
paper, exact-check receipts, source audits, metadata, configuration, and hash manifest.
`submission.zip.sha256` checks the archive as a whole. Regenerate after any edit with:

```sh
python lean/scripts/sync_submission.py
python checks/package.py
```

## Prepared later execution

No commands in this section have been run. From `lean/`, a later verification environment
can obtain the pinned dependencies, build the project, elaborate `scripts/Audit.lean`, then
run Comparator with the supplied configuration and NanoDa enabled. The configuration permits
only the standard Lean/Mathlib axioms `propext`, `Quot.sound`, and `Classical.choice`; their
actual transitive use has not been measured by a runtime axiom audit.

The paper and [statement map](docs/statement-map.md) identify the external mathematical
foundations explicitly. Successful source synchronization is a reproducibility check, not a
replacement for kernel checking. Submission to Palomar itself remains a separate external step.
