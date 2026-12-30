# Local verification

The project uses the toolchain in [lean-toolchain](lean/lean-toolchain) and the dependencies pinned in the [manifest](lean/lake-manifest.json). The [Comparator configuration](lean/palomar/RTDMosaic/comparator.json), [Challenge](lean/palomar/RTDMosaic/Challenge.lean), [Solution](lean/palomar/RTDMosaic/Solution.lean) and [metadata](lean/palomar/RTDMosaic/formalization.yaml) follow the order of the [formalization map](docs/FORMALIZATION.md).

Use Python 3.11 or later with assertions enabled. The schema check uses [requirements.txt](checks/requirements.txt), the manuscript check uses `pdftotext`, and Comparator requires local `leanexport`, `comparator`, `con-ron` and `nanoda_bin` tools compatible with the toolchain. Run the checks from the package root.

```sh
(cd lean && lake build)
python3 -B checks/catalogue.py --schema
python3 -B checks/check_package.py
python3 -B checks/verify.py
python3 -B checks/verify_local.py
python3 -B checks/comparator.py
python3 -B checks/check_routes.py
```

The local Comparator script runs the declaration audit and writes the proof dependencies to `lean/.lake/route_deps.tsv`. The route check compares them with the references in the TeX proofs. The [verification record](checks/VERIFICATION.md) describes the scope of the executable tests.

The [archive](palomar-source.zip) contains the source, manuscript and local checks. From the repository copy, the following commands verify the distribution.

```sh
python3 -B checks/build_archive.py --check
sha256sum --quiet -c MANIFEST.sha256
```
