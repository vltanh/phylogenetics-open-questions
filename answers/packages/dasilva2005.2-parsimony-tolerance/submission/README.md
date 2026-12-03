# Palomar source archive

The archive contains the manuscript, implementation, independent
checks, draft Lean project and the standalone Palomar Challenge,
Solution, Comparator configuration and v0.4 metadata. All seven
proof declarations are unfinished.

From this directory, verify the archive with `sha256sum -c SHA256SUMS`.
From the package root, run `python checks/sync_palomar.py` and
`python checks/package_submission.py` to regenerate it. The included
Lean manifests pin the toolchain and Mathlib. Lean and Comparator
execution were deferred.
