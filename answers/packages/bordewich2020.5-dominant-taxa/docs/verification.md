# Verification record

[Lean 4.37.0-rc1](../lean/lean-toolchain) and its [pinned dependencies](../lean/lake-manifest.json) compile the proof library and exported Solution. The [axiom report](axiom-audit.txt) lists the dependencies of library results and their exported counterparts. The proof audit checks all declarations of the local library and Solution. The exported statements pass Comparator with the default Lean kernel, verified Con-Ron and NanoDa.

[Independent tests](../checks/verify.py) compare every dense four-label table to binary forks, cycles and a separate enumeration of top networks with two reticulations. The checks recover triplets from the returned graphs and compute the level by extracting biconnected components. They compare greedy width with enumeration of split choices. Nested factors, negative integer labels, cycle profiles with missing observations, universal networks and long paths on rank-two generators exercise the [solver](../decompose.py) and [top block search](../topology.py).

See the [proof map](FORMALIZATION.md) and [commands](../VERIFICATION.md).
