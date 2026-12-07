# Reproduce the Lean verification

Run `sha256sum -c submission.zip.sha256` and extract [submission.zip](submission.zip). The project pins Lean `leanprover/lean4:v4.37.0-rc1` and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The Lake manifest pins the transitive dependencies.

From `lean/`, use `lake build` and `lake env lean -DwarningAsError=true scripts/Audit.lean` to build and audit the solution. The [Comparator configuration](lean/palomar/PIPProfileGibbs/comparator.json) pairs the Challenge and Solution modules. The [Palomar record](lean/palomar/PIPProfileGibbs/formalization.yaml) gives the alignment with the manuscript.

From the package root, run `python -B checks/verify.py` for the finite lattice checks and `python -B checks/build_submission.py` to regenerate the source archive.
