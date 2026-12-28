# Verification record

[Lean 4.37.0-rc1](../lean/lean-toolchain) and its [pinned dependencies](../lean/lake-manifest.json) compile the proof library and exported Solution. The [axiom report](axiom-audit.txt) lists the dependencies of library results and their exported counterparts. The proof audit checks all declarations of the local library and Solution. The exported statements pass Comparator with the default Lean kernel, verified Con-Ron and NanoDa.

[Independent checks](../checks/verify.py) construct directed graphs, verify the source hypotheses from reachability and calculate distances by summing over symmetric differences. They test interval networks, products of chains, serial diamonds, rooted trees, zero-weight hybrids, extra labels and both ambiguity examples. Perturbations include asymmetric errors and diagonal errors. The tests compare every vertex, label, arc, order entry and weight to the source, including perturbations of $0.999\lambda/4$.

The [hybrid example](../checks/hybrid.json) is checked against the midpoint of the graph-generated arrays. The [proof map](FORMALIZATION.md) gives the formal scope and the [commands](../VERIFICATION.md) reproduce the checks.
