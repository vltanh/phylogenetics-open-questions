# Palomar review package

**Result status: Partial. Formal source status: source-reviewed, uncompiled.**

- Project path: `helmkamp2012.3-mutation-collapse-design/lean`.
- Comparator path relative to the project: `palomar/MutationCollapse/comparator.json`.
- Metadata: `palomar/MutationCollapse/formalization.yaml`.
- Independent statements: 27 theorem targets and 15 compared definitions.
- Manuscript: `docs/paper.pdf`; exact scope: `docs/COVERAGE.md`.
- Toolchain: Lean/Mathlib `v4.37.0-rc1`, with exact manifest revisions.

`submission.zip` contains the complete project, paper, exact solver, checks,
research record, and license. Its payload is listed in
`submission-manifest.json`; the archive hash is in `submission.zip.sha256`.
Rebuild or verify the unchanged handoff with:

```sh
python checks/package_submission.py
python checks/package_submission.py --check
```

The archive is ready for submission validation. It has not been sent to
Palomar. The independent Challenge imports only Mathlib, repeats the model
definitions literally, and has intentional theorem placeholders. The Solution
also imports only Mathlib and supplies the same statements with source proofs.

Future machine validation, **not run here**:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/MutationCollapse/comparator.json
```

The strict comparator permits only `propext`, `Classical.choice`, and
`Quot.sound`, and enables NanoDa. Do not weaken those settings to obtain
acceptance. Source checks and exact arithmetic experiments do not establish
successful elaboration or kernel acceptance.
