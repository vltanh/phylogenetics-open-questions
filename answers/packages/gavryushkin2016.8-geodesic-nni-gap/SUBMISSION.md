# Prepared Palomar submission

**Partial; source-reviewed and uncompiled.** No external submission was made.

Project path: `gavryushkin2016.8-geodesic-nni-gap/lean` in the repository, or `lean` after unpacking this directory.

- Challenge module: `GeodesicNNIGap.Challenge`
- Standalone Solution module: `GeodesicNNIGap.Solution`
- Namespace: `GeodesicNNIGapChallenge`
- Targets: 75
- Comparator: `lean/palomar/GeodesicNNIGap/comparator.json`
- Official v0.4 metadata: `lean/palomar/GeodesicNNIGap/formalization.yaml`
- Lean/Mathlib pin: v4.37.0-rc1, complete dependency lockfile
- Archive: `palomar-submission.zip`, with `MANIFEST.sha256` and archive hash sidecar

The Challenge and Solution independently repeat the definitions and statements, following the Fischer reference layout. The Solution imports only Mathlib. Its source has no target admissions or custom axioms. Exact source alignment is checked without compiling. The geometric formalization boundary is documented in `REVIEW.md` and in the metadata fidelity field.

Non-compilation verification:

```sh
python3 checks/verify.py
python3 lean/scripts/sync_targets.py --check
python3 checks/build_archive.py --check
```

Future validation gate, not run in this task:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/GeodesicNNIGap/comparator.json
```

The comparator permits only `propext`, `Classical.choice`, and `Quot.sound`. The prepared axiom audit has not been executed. Further independent mathematical and priority review should accompany submission.
