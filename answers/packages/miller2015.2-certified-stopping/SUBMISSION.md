# Palomar submission package

The result is **Claimed**. The pinned build, axiom audit and default-kernel Comparator accepted all 43 targets. This layout follows the repository's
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
are present. The pinned build and axiom audit cover both canonical proofs and the standalone replay.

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

## Reproduce the kernel checks

Run from `lean/`:

```sh
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/CertifiedStopping/comparator.json
```

The compiled audit found only the standard Lean/Mathlib axioms `propext`, `Quot.sound`,
and `Classical.choice`. The local Comparator replay used Lean’s default kernel
with NanoDa disabled in a temporary configuration because NanoDa was unavailable.

The paper and [statement map](docs/statement-map.md) identify the external mathematical
foundations explicitly. Successful source synchronization is a reproducibility check, not a
replacement for kernel checking. Submission to Palomar itself remains a separate external step.
