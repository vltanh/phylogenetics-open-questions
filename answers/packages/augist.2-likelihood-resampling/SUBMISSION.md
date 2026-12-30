# Local verification

The project uses the toolchain in [lean-toolchain](lean/lean-toolchain) and the dependencies pinned in the [manifest](lean/lake-manifest.json). The [comparator](lean/palomar/AugistLikelihood/comparator.json), [Challenge](lean/palomar/AugistLikelihood/Challenge.lean), [Solution](lean/palomar/AugistLikelihood/Solution.lean) and [metadata](lean/palomar/AugistLikelihood/formalization.yaml) share the statement order in the [proof map](docs/FORMALIZATION.md).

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

## Mesquite release check

Use the original [Linux release archive](https://github.com/MesquiteProject/MesquiteCore/releases/download/v4.03-build1133/Mesquite_4.03_build1133_Linux.tgz), SHA256 `7721d46e40b4ef7486f140cc1d1c7e2956ad580f5c17c7714ce5a2be9891fefb`. Extract it in a private working directory. Set `MESQUITE_DIR` to its unmodified `Mesquite_Folder`. Put the JDK 17 compiler and runtime, Bash, GNU coreutils, `Xvfb`, `xauth` and `mcookie` on the path. Choose an existing scratch directory outside the package as `BUILD_DIR`.

```sh
bash checks/mesquite.sh "$BUILD_DIR"
```

The script compiles the modules and runs headless fixtures. It then uses a private release copy and a virtual display for native NEXUS import, module hiring, weighted tree storage and consensus. The optional second argument `--headless` runs just the first stage. Logs and generated test projects remain in the new directory printed by the script.

## Source distribution

The [archive](palomar-source.zip) contains the source, manuscript and local checks. Verify the archive and [manifest](MANIFEST.sha256) in the repository copy using

```sh
python3 -B checks/build_archive.py --check
sha256sum --quiet -c MANIFEST.sha256
```

See the [verification record](checks/VERIFICATION.md) for the scope of each check.
