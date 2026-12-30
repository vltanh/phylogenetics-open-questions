# Verification record

[Lean 4.37.0-rc1](../lean/lean-toolchain) and its [pinned dependencies](../lean/lake-manifest.json) compile the proof library and exported Solution. The [axiom report](axiom-audit.txt) lists the dependencies of library results and their exported counterparts. The proof audit checks all declarations of the local library and Solution. The exported statements pass Comparator with the default Lean kernel, verified Con-Ron and NanoDa.

[Independent graph checks](../checks/verify.py) read the rows and literal edges. Complete alignment dynamic programming checks the closed optimum formulas on small weighted instances. Separate routines extract connected components and compute reachability in the component graph for both choices of tail, both row orders and both directions. They enumerate adaptive policies, ties, bounded planning and residual states of the short-row construction.

See the [proof map](FORMALIZATION.md) and [commands](../VERIFICATION.md).
