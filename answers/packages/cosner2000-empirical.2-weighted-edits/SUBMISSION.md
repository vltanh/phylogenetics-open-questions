# Standalone Palomar source

`submission.zip` contains the TeX and PDF, exact finite checks, reference code and Lake project. Rebuild with `python -B checks/build_submission.py`. The manifest and archive checksum pin the bytes.

The Lean toolchain is `leanprover/lean4:v4.37.0-rc1`, with Mathlib at `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` and all transitive pins recorded. Python checks use the standard library.

Lean proves the signed block substitutions, the bounded-length inverted-transposition paths and the rational cost inequalities. The manuscript handles strip geometry, circular transfer and the composition of the approximation and complexity arguments. The reference implements the cheap ordinary transposition branch and tests the substitutions and small exact distances.
