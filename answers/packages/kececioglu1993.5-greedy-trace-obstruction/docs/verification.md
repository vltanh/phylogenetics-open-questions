# Verification record

[Lean 4.37.0-rc1](../lean/lean-toolchain) and its [pinned dependencies](../lean/lake-manifest.json) compile the proof library and exported Solution. The [axiom report](axiom-audit.txt) lists the dependencies of library results and their exported counterparts. The proof audit checks all declarations of the local library and Solution. The exported statements pass Comparator with the default Lean kernel, verified Con-Ron and NanoDa.

[Independent graph checks](../checks/check_graph.py) enumerate the boundary costs at both ends for 5 through 14 singleton rows, including the split at five and the final column. The continuation search compares the loss formulas with direct edge sums and computes the exact best score for the suffix of size nine. Dynamic programming on the full inputs through size eleven checks the optimum formula on its applicable range.

See the [proof map](FORMALIZATION.md) and [commands](../VERIFICATION.md).
