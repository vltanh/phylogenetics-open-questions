# Proof and verification scope

The input is a nonempty profile of compressed rooted 1-nested networks on a common nonempty taxon set. The graph representation is equivalent to the compatible set-pair system by Huber, Moulton and Spillner’s Theorem 12. Their Lemma 20 gives the strict one-half and two-thirds thresholds for the protected seed. [Primary source](https://doi.org/10.7155/jgaa.00633)

| Lean declarations | Scope |
| --- | --- |
| `obstruction_card`, `obstruction_test` | Companion-closed choices are feasible exactly when they avoid every minimal obstruction, each of size two or three. |
| `universal_loose` | The isolated generators and required features form a compatible closed system and equal the common intersection of all maximal systems. |
| `greedy_optimal` | The fold over a complete priority list returns a compatible extension of the protected seed that is lexicographically greatest. |
| `default_protection` | The strict majority thresholds give a compatible subset of the observed system. |

The manuscript proves correspondence with the tree rules, graph reconstruction, algorithmic bounds, completeness of the weighted deletion search and the hardness restriction to three depth-two trees with support-one informative clusters. The executable checker compares the rules and search against exhaustive closed choices and tests the subdivision reduction on all simple graphs of the test order. It reconstructs output networks and checks their encodings from directed paths. The base three-input hardness is due to Bryant’s Theorem 6.4. [Executable checker](../checks/verify.py) · [Bryant’s thesis](https://ir.canterbury.ac.nz/items/8a48e28a-c44f-4535-bcec-8c84871364ad)
