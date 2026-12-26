# Palomar review and submission package

**Question status: Partial. Lean status: source-reviewed, uncompiled.**

The archive is structurally prepared for Palomar review. It contains a pinned Lean project, an independent Challenge importing only Mathlib, a matching Solution, comparator configuration, v0.4 metadata, paper sources/PDF, exact checks, audit scripts, source snapshot, license, and checksums. Nothing has been submitted.

## Paths

| Item | Path |
| --- | --- |
| Project path in the repository | `bhatt2026.2-haar-correction/lean` |
| Project path after extracting this directory's ZIP | `lean` |
| Challenge module | `HaarCorrection.Challenge` |
| Solution module | `HaarCorrection.Solution` |
| Comparator | `lean/palomar/HaarCorrection/comparator.json` |
| Metadata | `lean/palomar/HaarCorrection/formalization.yaml` |
| Targets | 29 theorems in namespace `HaarCorrectionChallenge` |

Lean and Mathlib are pinned to `v4.37.0-rc1`; the manifest pins Mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` and pins transitive dependencies. Definitions and target signatures are checked against the library by `lean/scripts/sync_submission.py`.

## Completed checks

- Mathematical/source cross-review by the authoring, coordinating, and independent question agents.
- Exact rational tests in `checks/verify.py`; saved output in `checks/verification.json`.
- Independent Challenge definitions and 29 target signatures identical to the library/Solution.
- No source proof holes or added axioms in the library/Solution; only Challenge placeholders remain.
- Metadata validated against the bundled official v0.4 schema.
- PDF rendered and visually inspected; archive contents checked against local files and SHA-256 manifests.

## Remaining formal gates

The task did not require compilation. These commands have **not** been run successfully for this draft:

```sh
cd lean
lake exe cache get
lake build HaarCorrection
lake build Palomar
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/HaarCorrection/comparator.json
```

`Audit.lean` requests axiom dependencies for all 55 library theorem declarations. Inspect its output and reject any dependencies beyond `propext`, `Quot.sound`, and `Classical.choice`. The comparator configuration requests these axioms and enables NanoDa; no executable audit or comparator pass is claimed. Compilation may uncover elaboration or API-name issues despite source review.

## Mathematical interface

The normalized stochastic Haar and Yule labelled-tree formulas are explicit classical model assumptions, identically stated in the paper and `HaarYuleModel`. The new ratio, extremum, correction, and finite-kernel conclusions are proved from them. The stronger aggregate importance corollary has an explicit classical cardinality hypothesis `n!/2`; its counting correspondence is not a separate Lean label-isomorphism construction. The precise iid-Haar proposal is not identified with the source's complete Algorithm 2.

The paper also distinguishes standard geometric waiting-time and asymptotic-notation interpretations from the exact finite formal targets. Independent human and novelty review are pending.

## Reproduce packaging

```sh
python3 checks/verify.py
python3 checks/audit_sources.py
python3 lean/scripts/sync_submission.py
python3 checks/build_archive.py
sha256sum -c palomar-submission.sha256
```

The metadata validator requires PyYAML and jsonschema. Exact probability checks and the archive builder use only Python's standard library. The bundled schema was retrieved from the official `mathlib-initiative/formalization.yaml` repository on November 29, 2026. ZIP timestamps are fixed; rebuild after any source, paper, or status change.
