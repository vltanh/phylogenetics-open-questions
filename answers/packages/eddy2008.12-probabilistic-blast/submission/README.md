# Standalone Palomar source

`palomar-submission.tar.gz` contains the manuscript, reference implementation, checks, license and Lean project. Compare it against `SHA256SUMS` and extract it to use the bundled README.

`lean/palomar/LocalHitOdds/formalization.yaml` registers ten draft declarations. The project pins Lean 4 v4.37.0-rc1 and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The proofs are unfinished, with compilation and Comparator deferred. Regenerate Challenge and Solution with `python checks/sync_palomar.py`. Regenerate the byte-checked archive with `python checks/package_submission.py`.
