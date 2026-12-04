# Standalone Palomar draft

`submission.zip` includes the TeX, PDF, exact reference checks, and Lake project. The manifest and archive checksum pin the bytes. Run `python -B checks/build_submission.py` to rebuild the archive from this directory.

Lean `leanprover/lean4:v4.37.0-rc1` and Mathlib at commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` are pinned in `lean/` along with the transitive revisions. The reference check uses the standard Python library.

Challenge and Solution give five matching draft declarations for crossing rooted clusters, the yes and no threshold arithmetic, orienting the splits at a retained leaf, and the anchor optimum identity. The geometry producing the conflicts, executable reduction, and NP-completeness composition remain in the paper and exact checks. All five Lean proofs are unfinished. Lean compilation and Comparator execution were deferred.
