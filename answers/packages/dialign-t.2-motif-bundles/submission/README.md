# Palomar source archive

`palomar-submission.tar.gz` contains the TeX/PDF manuscript, prototype and
checks, main Lean draft, and standalone Palomar Challenge, Solution,
Comparator configuration and v0.4 metadata. All eight proof declarations
remain unfinished.

Verify the bundle from this directory with `sha256sum -c SHA256SUMS`.
Regenerate it from the package root with `python checks/sync_palomar.py`
and `python checks/package_submission.py`. Dependency revisions are pinned
in the included manifests. Lean and Comparator runs are deferred.
