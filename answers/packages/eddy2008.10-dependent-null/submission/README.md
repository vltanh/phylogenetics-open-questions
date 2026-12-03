# Standalone Palomar source

Extract `palomar-submission.tar.gz` and use its README for the exact calibrator and checks. Compare its checksum against `SHA256SUMS`.

The project pins Lean 4 v4.37.0-rc1 and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The Palomar files list eleven unfinished proofs. Lean compilation and Comparator are deferred. Regenerate Challenge and Solution using `python checks/sync_palomar.py` and the archive using `python checks/package_submission.py`.
