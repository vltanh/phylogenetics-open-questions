# Standalone Lean source

[submission.zip](submission.zip) contains the pinned Lean 4.37.0-rc1 project and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The standalone Challenge states the targets against Mathlib. The Solution uses the same standalone definitions and proves the matching targets.

Run from the package directory.

    sha256sum -c submission.zip.sha256
    python -B checks/verify.py
    (cd lean && lake build)
    (cd lean && lake env lean scripts/AuditDefs.lean && lake env lean scripts/Audit.lean)
    (cd lean && lake env lake comparator --config=palomar/ProfileGotoh/comparator.json)

The declaration audit allows `propext`, `Classical.choice` and `Quot.sound`. The default Comparator configuration uses Lean and NanoDa.

Run `python -B checks/build_submission.py` to reproduce the source archive and manifest.
