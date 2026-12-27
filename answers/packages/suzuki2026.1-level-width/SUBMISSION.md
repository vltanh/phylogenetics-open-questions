# Standalone source

Extract [submission.zip](submission.zip) and verify its [SHA-256](submission.zip.sha256) and [payload manifest](MANIFEST.json). The project in `lean/` pins the compiler in [lean-toolchain](lean/lean-toolchain) and the dependencies in [lake-manifest.json](lean/lake-manifest.json).

The [Challenge](lean/palomar/LevelWidth/Challenge.lean) imports the definitions. The [Solution](lean/palomar/LevelWidth/Solution.lean) uses the library. See the [Comparator configuration](lean/palomar/LevelWidth/comparator.json), [metadata](lean/palomar/LevelWidth/formalization.yaml) and [proof map](docs/FORMALIZATION.md).

Run `python3 -B checks/build_submission.py` from the package root to build the archive from the payload.
