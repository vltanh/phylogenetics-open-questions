# Verification and formalization scope

The model uses a finite simple binary rooted DAG with no degree-$(1,1)$ subdivision vertices and with the root as the lowest stable ancestor of all leaves. Recoverability permits intermediate one-exit components. Input trinets are identified up to rooted, leaf-label-preserving isomorphism. The Python decoder takes the complete trinet table of such a network.

The published sources separate the hierarchy and component questions. Van Iersel and Moulton's Theorem 1 characterizes binary cut-arc sets by trinets, and Theorem 2 gives a component criterion for encoding. For binary networks the distinct cut-arc sets coincide with the SN hierarchy obtained from the triplet systems of the trinets. ComputeSNTree constructs that hierarchy from the dense triplet system. The level-2 algorithm reconstructs the whole network in its specified class. [Van Iersel and Moulton](https://doi.org/10.1007/s00285-013-0683-5) · [Huber, Moulton and Wu](https://doi.org/10.1007/s00357-018-9279-5) · [Jansson, Nguyen and Sung](https://doi.org/10.1137/S0097539704446529) · [Van Iersel, Kole, Moulton and Nipius](https://doi.org/10.1016/j.ipl.2022.106300)

The Lean targets follow the proof in the corresponding restricted models.

- `saturation_least_closed` proves that at most the number of leaves many rounds of the pair rule compute the least closed superset of a nonempty seed. `pair_closures_enumerate` proves that every nonsingleton closed set in a laminar system is the closure of a pair. The Python version uses a queue to apply the same implications.
- `nested_path_hull` identifies the raw arc set obtained by taking a smaller hull inside a larger one with the raw hull in the original directed graph, when the entries are reachable and the terminal sets are nested. Dominator selection, cleanup confluence and preservation of stable ancestors are manuscript arguments.
- `shortest_trace_recovers` proves that any shortest observed trace equals the actual list of component shapes when the latter is a sublist of every trace and appears as a candidate. `trim_longest_genuine_suffix` proves the analogous suffix removal for local extraction when one observed candidate attains the full downstream suffix. The graph-specific witness and component preservation arguments are manuscript results.

The executable demonstrations compare recovered hierarchies, ordered shapes and local restrictions with direct graph decomposition. The independent check constructs restrictions from enumerated directed paths, decomposes blocks by undirected connectivity after arc deletion, varies nested one-exit shapes, and checks the published parity pair. The parity graphs have one nontrivial block each and the same induced trinet table, and have different numbers of vertices reaching all leaves. [Labelled level-three collision](https://doi.org/10.1016/j.ipl.2022.106300) · [Parity examples](https://doi.org/10.1093/sysbio/syu076)

Run the Lean commands from the `lean` directory in the extracted source archive.

~~~sh
lake +leanprover/lean4:v4.36.0 build
lake +leanprover/lean4:v4.36.0 env lean scripts/Audit.lean
lake +leanprover/lean4:v4.36.0 comparator --config=palomar/TrinetDecomposition/comparator.json
~~~
