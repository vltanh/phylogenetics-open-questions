# Local verification

The project uses the toolchain in [lean-toolchain](lean/lean-toolchain) and the dependencies pinned in the [manifest](lean/lake-manifest.json). The [comparator](lean/palomar/ThreeStateBlocks/comparator.json), [Challenge](lean/palomar/ThreeStateBlocks/Challenge.lean), [Solution](lean/palomar/ThreeStateBlocks/Solution.lean) and [metadata](lean/palomar/ThreeStateBlocks/formalization.yaml) share the statement order in the [proof map](docs/FORMALIZATION.md).

Run the following commands from this package using Python 3.11 or later. The metadata schema check uses [requirements.txt](checks/requirements.txt). The manuscript check uses `pdftotext`. Comparator requires local `leanexport`, `comparator`, `con-ron` and `nanoda_bin` tools compatible with the pinned toolchain. Set `LEAN_NUM_THREADS` as needed.

```sh
(cd lean && lake build)
python3 -B checks/catalogue.py --schema
python3 -B checks/check_package.py
python3 -B checks/verify.py
python3 -B checks/comparator.py
python3 -B checks/check_routes.py
```

Comparator invokes the declaration audit and writes the proof dependencies to `lean/.lake/route_deps.tsv`. Its local export configuration uses verified Con-Ron and NanoDa in addition to Lean. No network service is involved in the proof comparison.

## Source distribution

The [archive](palomar-source.zip) contains the source, manuscript and local checks. Verify the archive and [manifest](MANIFEST.sha256) in the repository copy using

```sh
python3 -B checks/build_archive.py --check
sha256sum --quiet -c MANIFEST.sha256
```

See the [verification record](checks/VERIFICATION.md) for the scope of each check.
