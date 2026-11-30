# Palomar submission package

## Coordinates

- Question: `sayyari2016.3`
- Paper: `docs/paper.pdf` (source `docs/paper.tex`)
- Lean project root: `lean/`
- Challenge module: `ScalarSupport.Challenge`
- Solution module: `ScalarSupport.Solution`
- Namespace: `ScalarSupport`
- Comparator: `lean/palomar/ScalarSupport/comparator.json`
- Metadata: `lean/palomar/ScalarSupport/formalization.yaml`
- Metadata schema: vendored official dispatcher and v0.4 schema beside metadata
- Lean: `v4.37.0-rc1`
- Mathlib: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`
- Targets: 28 independent declarations, complete Solution proof bodies
- License: Apache-2.0, inherited from the repository
- Status: AI-assisted, source-reviewed, uncompiled research draft; not externally submitted

Use the immutable commit of the individual question PR when submitting. This package does not invent a commit hash before the organizing agent creates that PR.

## Contents and integrity

`submission.zip` contains this complete question directory, excluding only build products, caches, itself and the repository's dependency checkout. `MANIFEST.sha256` hashes every source artifact inside the bundle except the manifest itself. Recreate the archive with:

```sh
python checks/source_audit.py
python checks/package.py
```

The archive has deterministic paths, ordering and timestamps. The PDF was built with two LaTeX passes and visually reviewed. All accompanying Python calculations use rational arithmetic.

## Submission boundary

The source is prepared for Palomar review, but the user explicitly requested no Lean compilation. Therefore no compilation, kernel checking, axiom inspection, comparator, NanoDa execution or external submission has taken place. The independent Challenge intentionally admits target statements; the Solution and library do not. Do not report Challenge placeholders as unfinished Solution proofs.

A future authorized machine-check sequence is:

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
```

Then run the configured Palomar Comparator/NanoDa in the submission service. The two standalone modules declare the same names independently and must not be co-imported. The axiom audit imports only the complete Solution, which contains every proof-library declaration. Build failure would require fixing source and resynchronizing snapshots with `python scripts/sync_submission.py --write` before repeating source checks and rebuilding the bundle.

## Formalization boundary

The paper's algebraic characterization, real-to-binary completion theorem, calibrated channel bridge, valid high-support instances, and explicit Product Partition equivalence are all supplied as complete Lean source proofs. Conventional NP membership, the cited source-problem complexity and polynomial bit-cost deductions are in the paper. Machine encodings, complexity classes and Python runtime are not formalized in Lean.
