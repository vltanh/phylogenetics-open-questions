# Palomar source archive

`palomar-submission.tar.gz` bundles the TeX/PDF manuscript, reference
implementation and checks with an isolated Lean project. Its
`lean/palomar/ReorderedAlignM/` contains Challenge, Solution, Comparator
configuration and the v0.4 formalization manifest. The proposed targets
still contain eight unfinished proofs.

Use `sha256sum -c SHA256SUMS` from this directory to verify the archive.
To regenerate from the package root, run `python checks/sync_palomar.py`
and `python checks/package_submission.py`. Toolchain and Mathlib revisions
are locked in the Lean project's manifests. Lean and Comparator remain unrun.
