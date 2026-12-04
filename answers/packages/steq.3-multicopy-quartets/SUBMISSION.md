# Submission

The paper and source use Apache-2.0 for the material contributed here. The cited publications retain their own terms.

- [PDF](docs/paper.pdf)
- [Standalone Palomar and Lean source archive](MultiCopyMetric-source.tar.gz)
- [Complete source, checks, and manuscript bundle](submission.zip) with [SHA-256](submission.zip.sha256)

Run the exact checks using `python -B checks/verify.py` from the package directory. Run `python -B checks/build_submission.py` there to rebuild both archives. The builder compares theorem interfaces, verifies the standalone archive, and checks the contents of the complete archive against its manifest.

The project pins Lean `leanprover/lean4:v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The four Palomar targets are unfinished. Lean compilation, proof completion, Comparator and registration are deferred.
