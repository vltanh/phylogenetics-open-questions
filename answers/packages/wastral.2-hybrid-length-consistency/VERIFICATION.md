# Verification

Use the [Lean toolchain](lean/lean-toolchain) and [dependency revisions](lean/lake-manifest.json) in this package. Run the commands from the package root.

```sh
python3 -m pip install -r checks/requirements.txt
python3 -B checks/verify.py
python3 -B checks/independent_ctmc.py
python3 -B checks/verify_weighting.py
python3 -B checks/fields.py
python3 -B lean/scripts/sync_targets.py --check
(cd lean && lake exe cache get && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/comparator.py
python3 -B checks/build_archive.py --check
sha256sum -c MANIFEST.sha256
```

The [formal scope](docs/FORMALIZATION.md) distinguishes the model assumptions from the verified declarations. The [audit](lean/scripts/Audit.lean) inspects transitive dependencies of the library and Solution. It permits only `propext`, `Classical.choice` and `Quot.sound`. The separate Challenge contains the statement placeholders. Comparator uses fresh exports for the [pinned interface](lean/palomar/HybridConsistency/comparator.json) and checks them with Lean, NanoDa and verified Con-Ron.

The [archive](palomar-source.zip) includes the manuscript, Lean sources, pinned package metadata and executable checks. Its [checksum](palomar-source.zip.sha256) and the package manifest are external to the archive. Run `python3 -B checks/build_archive.py` to reproduce it.
