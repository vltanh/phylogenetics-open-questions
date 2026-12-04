# Standalone Palomar draft

`submission.zip` contains the TeX and PDF, exact finite checks, reference code and Lake project. Rebuild with `python -B checks/build_submission.py`; the manifest and archive checksum pin the bytes.

The Lean toolchain is `leanprover/lean4:v4.37.0-rc1`, with Mathlib at `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` and all transitive pins recorded. Python checks use the standard library.

The five draft declarations state the block substitutions, the mixed-sign cost bound and the empirical reweighting inequality. The permutation graph, strip geometry, circular transfer, and approximation and complexity composition are proved in the paper. The reference implements the cheap ordinary transposition branch and tests the substitutions and small exact distances. Other branches use the published sorting algorithms as subroutines. All five Lean proofs are unfinished. Lean compilation and Comparator were deferred.
