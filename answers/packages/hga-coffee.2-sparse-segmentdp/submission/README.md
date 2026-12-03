# Palomar source archive

The source archive contains the manuscript in TeX and PDF, executable
reference and checks, draft Lean code and a standalone Challenge,
Solution, Comparator configuration and v0.4 metadata. Nine draft
proofs are unfinished.

Run `sha256sum -c SHA256SUMS` from this directory to verify the archive.
From the package directory, run `python checks/sync_palomar.py` and
`python checks/package_submission.py` to regenerate it. Toolchain
and Mathlib are pinned in Lean's manifests. Lean and Comparator
were deferred.
