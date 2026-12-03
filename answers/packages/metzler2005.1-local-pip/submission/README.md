# Standalone Palomar source

Extract `palomar-submission.tar.gz` and follow the bundled README. Its SHA-256 is recorded in `SHA256SUMS`.

The project pins Lean 4 v4.37.0-rc1 and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Ten theorem proofs remain unfinished. Lean compilation and Comparator were deferred. Regenerate Challenge and Solution using `python checks/sync_palomar.py` and the source archive using `python checks/package_submission.py`.
