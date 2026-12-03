# Standalone Palomar source

`palomar-submission.tar.gz` contains the manuscript, implementation, checks, license and Lean project. Compare its checksum against `SHA256SUMS` and extract it to use the instructions in the archive's README.

`lean/palomar/PolymerTempering/formalization.yaml` identifies 12 draft targets. The project pins Lean 4 v4.37.0-rc1 and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The proofs remain unfinished and Lean compilation and Comparator are deferred. Regenerate Challenge and Solution with `python checks/sync_palomar.py`. Regenerate and byte-check the archive with `python checks/package_submission.py`.
