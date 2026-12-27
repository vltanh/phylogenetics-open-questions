# Reproduce the Lean verification

Check `sha256sum -c submission.zip.sha256` and extract [submission.zip](submission.zip). The Lean project uses `leanprover/lean4:v4.37.0-rc1` and Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. `lean/lake-manifest.json` pins the transitive dependencies.

From `lean/`, run `lake build` and `lake env lean -DwarningAsError=true scripts/Audit.lean`. The challenge and solution entry points, Comparator configuration and Palomar v0.4 record are in [lean/palomar/RFWorklist](lean/palomar/RFWorklist). The solution imports [the verified declarations](lean/RFWorklist/Verified.lean), and the audit imports those declarations and their definitions.

From the extracted package root, run `python -B checks/verify.py` to check the Python implementation and `python -B checks/build_submission.py` to reproduce the source archive. For the differential check, put the RealLCA source at revision `583228a8185e7207f682020f91cf892a3b510c1f` and NetworkX 3.4.2 on the Python module path and run `python -B checks/compare_reallca.py`.
