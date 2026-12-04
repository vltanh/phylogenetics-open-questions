# Standalone Palomar draft

The standalone `submission.zip` contains the TeX, PDF, exact reference code and checks, and pinned Lake project. Rebuild it with `python -B checks/build_submission.py`. The manifest and checksum identify all archived bytes.

The `lean/` subdirectory pins Lean `leanprover/lean4:v4.37.0-rc1` and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. All transitive revisions are locked. The numeric reference uses the Python standard library.

The five draft declarations cover the counting implications for projection and expansion, the lost-adjacency bound, and the subset message and witness identities. The order and tree geometry, exact solver assembly, and computational bound remain in the paper and checks. All five Lean proofs are unfinished. Lean compilation and Comparator were deferred.
