# Local verification and archive

The standalone archive is `palomar-submission.zip`, with `MANIFEST.sha256` and `palomar-submission.zip.sha256`. `python3 checks/build_package.py` recreates them; `python3 checks/check_package.py` checks source/interface consistency, official metadata schema, manifest and actual ZIP member bytes, hashes and CRCs. PyYAML and jsonschema are needed for the latter; the exact mathematical checker uses only the standard library.

```sh
python3 checks/verify.py
python3 lean/scripts/sync_interfaces.py --check
python3 checks/check_package.py
cd lean
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/BiconvexInput/comparator.json
```

The project directory is `answers/packages/gusfield2004-optimal.1-biconvex-input-models/lean` in the repository, or `lean/` in the extracted package. The Comparator configuration and formalization metadata are in `palomar/BiconvexInput/` relative to this directory. The Challenge and Solution declare the same targets in separate modules. See [verification](VERIFICATION.md) and the [statement map](docs/PAPER_LEAN_MAP.md).
