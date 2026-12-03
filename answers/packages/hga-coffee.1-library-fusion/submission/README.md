# Standalone Palomar source

The archive contains the manuscript, synthetic fixtures, reference
program, exact checks, draft Lean project, Challenge, Solution and
Comparator configuration and v0.4 metadata. All nine proof targets
are explicitly unfinished.

Verify it here with `sha256sum -c SHA256SUMS`. From the package root
run `python checks/sync_palomar.py` and
`python checks/package_submission.py` to regenerate the archive.
Lean, Mathlib and transitive Lake dependencies are pinned. Lean
and Comparator compilation are deferred.
