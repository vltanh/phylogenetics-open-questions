# Standalone source archive

`palomar-submission.tar.gz` contains the manuscript, implementation, its checks, the license and the Lean project. Run `sha256sum -c SHA256SUMS` before extracting it and see the bundled README for replay.

The [statement map](../lean/palomar/LocalHitOdds/formalization.yaml) records the Lean scope. The project pins Lean 4 v4.37.0-rc1 and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Regenerate the challenge with `python3 checks/sync_palomar.py` and the archive with `python3 checks/package_submission.py` from the package directory.
