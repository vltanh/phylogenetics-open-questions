# Standalone Palomar draft

The standalone `submission.zip` includes the manuscript, exact reference code and checks, and Lake project. Its checksum and manifest pin the payload bytes. Rebuild it from this directory with `python -B checks/build_submission.py`.

Lean `leanprover/lean4:v4.37.0-rc1` and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` are pinned along with all transitive revisions. The reference checks use the Python standard library.

The five Lean declarations cover the resolution envelope, the equal proposal mass in both branches, conditioning on acceptance, and the expected-proposals inequality given the component-count bound. The graph geometry, local edit implementation, explicit component count and runtime analysis remain in the paper and exact checks. All five proofs are unfinished. Lean compilation and Comparator were deferred.
