# Standalone Palomar source

The Lean project and dependency lock are under `lean/`. Palomar
metadata, Challenge, Solution and Comparator are under
`lean/palomar/SegmentSkeletons/`. All ten solution proofs contain
an explicit `sorry`. Lean and Comparator compilation are deferred.

Run `python3 checks/verify.py` for the finite verification.
In the repository, `python3 checks/package.py --check` checks
the archive against the exact source bytes. The standalone ZIP
has a sibling `SHA256SUMS` file.
