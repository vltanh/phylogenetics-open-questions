# Reproduce the Lean verification

Check `sha256sum -c submission.zip.sha256` and extract [submission.zip](submission.zip). The Lean project pins `leanprover/lean4:v4.37.0-rc1` and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, with transitive revisions in the Lake manifest.

From `lean/`, run `lake build` and `lake env lean -DwarningAsError=true scripts/Audit.lean`. The [Comparator configuration](lean/palomar/FourPointSNR/comparator.json) matches the Challenge and Solution, and the [Palomar record](lean/palomar/FourPointSNR/formalization.yaml) aligns the verified statements with the manuscript.

From the package root, run `python -B checks/verify.py` for the probability checks and `python -B checks/build_submission.py` to regenerate the archive.
