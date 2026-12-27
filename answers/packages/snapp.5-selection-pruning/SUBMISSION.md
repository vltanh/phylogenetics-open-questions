# Standalone Lean source

[submission.zip](submission.zip) contains the manuscript, Python reference and Lean project. The project pins Lean 4.37.0-rc1 and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The standalone Challenge and Solution expose the same definitions and statements.

Run from the package directory.

    sha256sum -c submission.zip.sha256
    python -B checks/verify.py
    (cd lean && lake build)
    (cd lean && lake env lean scripts/AuditDefs.lean && lake env lean scripts/Audit.lean)
    (cd lean && lake env lake comparator --config=palomar/SelectionPruning/comparator.json)

The declaration audit permits `propext`, `Classical.choice` and `Quot.sound`. The default Comparator configuration uses Lean and NanoDa.

Run `python -B checks/build_submission.py` to regenerate the archive and verify its payload hashes.
