# Local verification

The project uses the toolchain in [lean-toolchain](lean/lean-toolchain) and the dependencies pinned in the [manifest](lean/lake-manifest.json). The [comparator](lean/palomar/IndependentSwitching/comparator.json), [Challenge](lean/palomar/IndependentSwitching/Challenge.lean), [Solution](lean/palomar/IndependentSwitching/Solution.lean) and [metadata](lean/palomar/IndependentSwitching/formalization.yaml) share the statement order in the [proof map](docs/FORMALIZATION.md).

Run the following commands from this package using Python 3.11 or later. The metadata schema check uses [requirements.txt](checks/requirements.txt). The manuscript check uses `pdftotext`. Comparator requires local `leanexport`, `comparator`, `con-ron` and `nanoda_bin` tools compatible with the pinned toolchain. Set `LEAN_NUM_THREADS` as needed.

```sh
(cd lean && lake build)
python3 -B checks/catalogue.py --schema
python3 -B checks/check_package.py
python3 -B checks/verify.py
python3 -B checks/verify_six.py
python3 -B checks/comparator.py
python3 -B checks/check_routes.py
```

Keep Python assertions enabled. The separate `verify_six.py` computation enumerates directed graphs and certifies separation through six leaves outside Lean.

Comparator invokes the declaration audit and writes the proof dependencies to `lean/.lake/route_deps.tsv`. Its local export configuration uses verified Con-Ron and NanoDa in addition to Lean. No network service is involved in the proof comparison.

The [archive](palomar-source.zip) contains the source, manuscript and local checks. The archive and [manifest](MANIFEST.sha256) exclude the separately packaged variants. With the repository copy, verify the distribution using

```sh
python3 -B checks/build_archive.py --check
sha256sum --quiet -c MANIFEST.sha256
```

See the [verification record](checks/VERIFICATION.md) for the scope of each check.
