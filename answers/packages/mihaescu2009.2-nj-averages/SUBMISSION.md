# Standalone Palomar draft

The archive `submission.zip` includes the TeX and PDF, the exact Python implementation and checks, and the independent Lake project in `lean/`. Use `submission.zip.sha256` and `MANIFEST.json` to check the bytes. Rebuild the archive from this directory with `python -B checks/build_submission.py`.

The Lean toolchain is `leanprover/lean4:v4.37.0-rc1`. Mathlib is locked at `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. See `lean/lake-manifest.json` for transitive pins. The numeric checks use the Python standard library.

`lean/palomar/NJAverages/` gives the v0.4 metadata, Comparator configuration, and nine matching theorem declarations in Challenge and Solution. The Lean interfaces cover shift invariance, score comparisons, preservation of the absolute row budget, halving of cherry errors, the one-outlier reduction formula, and the positive row budget at an individual NJ step given the witnesses from §3. The graph proof constructing witnesses, actual multi-step tree reduction, four-leaf terminal comparison, numerical sharp examples and the linear program remain in the paper or exact checks.

All nine Lean proofs are unfinished. Lean compilation and Comparator execution are deferred. The recorded verification covers PDF generation, exact rational test instances, declaration comparison and source-archive integrity.
