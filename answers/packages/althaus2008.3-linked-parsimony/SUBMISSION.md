# Verification

The [toolchain](lean/lean-toolchain), [Lake manifest](lean/lake-manifest.json) and [comparison targets](lean/palomar/LinkedParsimony/comparator.json) specify the local environment. Use Python 3.10 or later. The metadata check requires PyYAML and jsonschema. Comparator uses local `leanexport`, `lake comparator`, `nanoda_bin` and `con-ron` executables.

Run from the package root.

```sh
python3 -B checks/verify.py
python3 -B lean/scripts/sync_palomar.py --check
(cd lean && lake build && lake env lean scripts/Check.lean && lake env lean scripts/Audit.lean)
python3 -B checks/check_routes.py
python3 -B checks/metadata.py
python3 -B checks/comparator.py
sha256sum -c MANIFEST.sha256
```

[Comparator](checks/comparator.py) replays the declaration audit, exports the two interfaces separately and requests Lean, NanoDa and verified Con-Ron. [Verification scope](docs/AUDIT.md) distinguishes mathematical statements from graph encoding and program checks.

The deterministic archive builder is `python3 -B checks/make_submission.py`. The archive contains the manuscript, sources, licenses, metadata and executable checks. The [archive checksum](submission.zip.sha256) applies to the archive as distributed.
