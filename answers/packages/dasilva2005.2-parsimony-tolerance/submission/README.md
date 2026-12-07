# Palomar source archive

The archive contains the manuscript, executable, independent checks, Lean project, Comparator and formalization metadata.

Verify the archive with `sha256sum -c SHA256SUMS` from this directory. From the package root, use `python3 checks/sync_palomar.py` and `python3 checks/package_submission.py` to regenerate it. From `lean/`, use `lake build` and `lake env lean scripts/Audit.lean`.
