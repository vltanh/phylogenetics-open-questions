# Palomar submission source

Extract [submission.zip](submission.zip) to access the standalone Lean project in `lean/`. The project pins Lean `leanprover/lean4:v4.37.0-rc1` and Mathlib at `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, with transitive revisions in `lake-manifest.json`.

The paired declarations and Palomar v0.4 metadata are in `lean/palomar/RFWorklist/`. Three proofs are unfinished. Lean, Comparator, and NanoDa execution were deferred.

Run `python -B checks/verify.py` for the independent finite checks and `python -B checks/build_submission.py` to rebuild the archive. To run the optional published-code comparison, use `python -B checks/compare_reallca.py` with the RealLCA revision listed in that file and NetworkX 3.4.2 on the Python module path.
