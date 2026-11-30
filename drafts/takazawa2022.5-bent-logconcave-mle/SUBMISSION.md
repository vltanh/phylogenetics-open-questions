# Palomar submission package

**Status: Partial; source-reviewed Lean draft, uncompiled.** This package is prepared for submission; no external submission has been made.

Use `submission.zip`, or the project in `lean/`, following the reference directory `fischer2025-perfect.3-fixing-taxon-extremum`.

| Item | Path |
| --- | --- |
| Draft paper | `docs/paper.pdf` and `docs/paper.tex` |
| Canonical proof sources | `lean/BentLikelihood/` |
| Independent challenge | `lean/palomar/BentLikelihood/Challenge.lean` |
| Standalone solution | `lean/palomar/BentLikelihood/Solution.lean` |
| Comparator configuration | `lean/palomar/BentLikelihood/comparator.json` |
| Metadata | `lean/palomar/BentLikelihood/formalization.yaml` |
| Pinned environment | `lean/lean-toolchain`, `lean/lakefile.toml`, `lean/lake-manifest.json` |
| Axiom audit entry point | `lean/scripts/Audit.lean` |
| Scope and correspondence | `FORMAL_SCOPE.md` |
| Independent checks | `checks/verify.py`, `checks/static_review.py` |

The comparator configuration has 40 targets, imports independent definitions, permits only the three standard axioms `propext`, `Quot.sound`, and `Classical.choice`, and requests NanoDa. The Solution contains complete proof bodies with no source-level holes. The Challenge's 40 `sorry` terms are deliberate targets.

Before eventual machine certification, run the pinned Lean build, execute the axiom audit, and run Palomar's current Comparator/NanoDa workflow against the included configuration. These steps have **not** been run here, in accordance with the requested uncompiled-draft workflow. Compatibility with the pinned API was reviewed in source; elaboration issues may remain.

Local non-Lean reproduction from the question directory:

```sh
python -m pip install -r checks/requirements.txt
python checks/verify.py
python lean/scripts/sync_challenge_defs.py --check
python checks/static_review.py
python checks/package.py --check
```

The official v0.4 metadata schema is included at `research/formalization-v0.4.schema.json` for offline validation. `checks/package.py` regenerates the archive deterministically and updates `SHA256SUMS` and `submission.sha256`; `--check` verifies existing bytes without mutation.

Submission description: a partial finite-star answer to `takazawa2022.5`, providing a finite convex decomposition, a practical numerical fitting routine, and a complete weighted two-observation likelihood classification. Do not describe it as a proof of higher-dimensional tractability, a refutation of almost-sure uniqueness, or a machine-certified theorem.
