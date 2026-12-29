# Verification record

[Lean 4.37.0-rc1](../lean/lean-toolchain) and its [pinned dependencies](../lean/lake-manifest.json) compile the proof library and exported Solution. The [axiom report](axiom-audit.txt) lists the dependencies of library results and their exported counterparts. The proof audit checks all declarations of the local library and Solution. The exported statements pass Comparator with the default Lean kernel, verified Con-Ron and NanoDa.

[Independent tests](../checks/verify.py) check metric triangles, one-letter and longer-word edit costs, exact tied median pools and closure under repeated labels. They enumerate multisets on small examples, use seeded samples for larger ones, and test the strict and representative bounds on finite shortest-path metrics. The [instance generator](../witness.py) supplies the second table and exact rational witnesses.

[First-table tests](../checks/check_reduction.py) calculate weighted edit costs by dynamic programming, enumerate candidate medians and compare with [regression data](../checks/verification.json). See the [proof map](FORMALIZATION.md) and [commands](../VERIFICATION.md).
