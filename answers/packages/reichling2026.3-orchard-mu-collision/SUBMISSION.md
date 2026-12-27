# Submission

- [Rendered paper](docs/paper.pdf)
- [Standalone Palomar and Lean sources](OrchardMu-source.tar.gz)
- [Complete submission](submission.zip) and [SHA-256](submission.zip.sha256)

Run `python -B checks/verify.py` from this package directory for the exact checker and `python -B checks/build_submission.py` to rebuild the archives. The builder compares the theorem interfaces and verifies the manifest.

The toolchain and Mathlib are pinned in the standalone source. Run the build and axiom audit from the Lean project directory.

    lake build
    lake env lean scripts/Audit.lean
