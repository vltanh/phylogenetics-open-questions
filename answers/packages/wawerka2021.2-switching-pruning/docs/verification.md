# Verification record

[Lean 4.37.0-rc1](../lean/lean-toolchain) and its [pinned dependencies](../lean/lake-manifest.json) compile the proof library and exported Solution. The [axiom report](axiom-audit.txt) lists the dependencies of library results and their exported counterparts. The proof audit checks all declarations of the local library and Solution. The exported statements pass Comparator with the default Lean kernel, verified Con-Ron and NanoDa.

[Pruning checks](../checks/verify.py) enumerate switchings and arbitrary forbidden sets in small ranked graphs. They test binary shape, visibility, selected endpoints and weighted optima on the incidence construction. The output is compared against the [regression data](../checks/verification.json).

[Bound checks](../checks/verify_bound.py) construct root paths in the unfolding and enumerate label assignments. A separate calculation prunes and suppresses every switching before taking longest common prefixes. Each trace is tested for equality in a switching. The comparison includes repeated labels, absent taxa, unbalanced binary trees and the [strict example](../checks/gap.json).

[Executable checks](../checks/verify_lean.py) evaluate the Lean removal flags, signed minimum and certificate test on traces supplied by the Python implementation. See the [proof map](FORMALIZATION.md) and [commands](../VERIFICATION.md).
