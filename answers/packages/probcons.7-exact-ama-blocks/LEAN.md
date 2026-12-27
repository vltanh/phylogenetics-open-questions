# Lean verification

Lean `v4.37.0-rc1` and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` are pinned.

The [proof map](docs/paper_routes.tsv) identifies the verified score identity, ordered projections and global block optimum given valid local optima, rank characterization of mutual reachability, omission bound, monotonicity and one-residue Mirkin identity. The omission theorem takes a supplied upper bound on the discarded increments. The manuscript constructs that bound from pairwise increasing matchings. Construction and topological ordering of the SCC condensation, exact prefix decoding and its operation count, and the transfer from Consensus Clustering are manuscript results.

From an extracted archive run the following in its Lean project.

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
```

The [Comparator configuration](lean/palomar/ExactAMA/comparator.json) selects declarations from the Challenge and the proved Solution.
