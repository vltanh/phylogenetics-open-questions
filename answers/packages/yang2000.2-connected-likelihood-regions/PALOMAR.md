# Reproduction

Extract the [archive](submission/yang2000.2-connected-likelihood-regions.tar.gz) and enter the package directory. The Lean project is in `lean/`. Check the extracted files with `sha256sum -c MANIFEST.sha256`. The archive comparison command below applies to the repository checkout, which contains the archive itself.

```sh
python3 lean/scripts/sync_palomar.py --check
python3 checks/verify.py
python3 checks/source_audit.py
python3 checks/package.py --check
cd lean
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/MLRegions/comparator.json
```

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

The library and Solution use only propositional extensionality, classical choice and quotient soundness.
