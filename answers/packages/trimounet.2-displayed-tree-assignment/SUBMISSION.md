# Submission

- [Rendered paper](docs/paper.pdf)
- [Standalone Lean and Palomar source](DisplayedAssignment-source.tar.gz)
- [Full package](submission.zip) and [SHA-256 checksum](submission.zip.sha256)

From the package directory, run `python -B checks/verify.py` for the exact synthetic checks and `python -B checks/build_submission.py` to rebuild the deterministic archives. The builder checks the Palomar theorem interfaces and validates all archive payload hashes.

The archive pins Lean v4.37.0-rc1 and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The [proof map](docs/FORMALIZATION.md) describes the scope of the Lean statements and the declaration audit. Run `python3 -B checks/comparator.py lean` to compare the statements and solutions locally. The package contributions use Apache-2.0 and the cited works retain their original terms.
