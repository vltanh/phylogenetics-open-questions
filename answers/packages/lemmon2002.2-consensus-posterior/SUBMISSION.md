# Palomar submission package

Question: `lemmon2002.2`.

The project is under `answers/packages/lemmon2002.2-consensus-posterior/lean` in the catalogue.
Project path inside the standalone archive: `lean`.

| Item | Path relative to the project |
| --- | --- |
| Challenge module | `palomar/ConsensusPosterior/Challenge.lean` |
| Solution module | `palomar/ConsensusPosterior/Solution.lean` |
| Comparator configuration | `palomar/ConsensusPosterior/comparator.json` |
| Metadata | `palomar/ConsensusPosterior/formalization.yaml` |
| Toolchain | `lean-toolchain` |
| Pinned dependencies | `lake-manifest.json` |

The archive is prepared for submission; **it has not been submitted**. The pinned Lean build, axiom audit and Comparator passed. The 27 targets are independently stated from the copied definitions, with identical theorem signatures in Challenge and Solution. There are no intended admissions in the substantive proofs. The intentional Challenge holes are excluded from claims about proof admissions.

## Checks already performed

The exact arithmetic checks, source-admission scan, definition/signature synchronization, metadata-schema validation, PDF rendering review, and archive integrity checks are recorded in `docs/VERIFICATION.md`. The Lean checks cover all 27 targets.

## Reproduce the Lean checks

Run these from the `lean/` directory in an environment with Lean and the pinned dependencies available:

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_palomar.py --check
lake env lake comparator --config=palomar/ConsensusPosterior/comparator.json
```

Comparator accepted all 27 targets with Lean, NanoDa and verified con-ron. It may require its sandbox/runtime dependencies.

## Archive

From the question directory:

```sh
python3 checks/package.py
python3 checks/package.py --check
```

The first command rebuilds `submission/palomar-submission.zip` deterministically with a per-file `MANIFEST.sha256`. The second compares every archived byte to the current source and checks the manifest. `submission/SHA256SUMS` records the archive digest. The archive contains its own `LICENSE` and has no dependency on a parent-directory license.
