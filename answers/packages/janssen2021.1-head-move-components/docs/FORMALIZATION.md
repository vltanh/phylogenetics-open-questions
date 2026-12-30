# Correspondence between the paper and Lean

The [paper](paper.tex) and the [formalization manifest](../lean/palomar/HeadComponents/formalization.yaml) identify results by theorem label. The [Challenge](../lean/palomar/HeadComponents/Challenge.lean) imports definitions and the [Solution](../lean/palomar/HeadComponents/Solution.lean) applies the declarations below. The [reference check](../checks/check_routes.py) uses the direct dependencies of these proofs.

| Paper result | Proof source | Declaration |
| --- | --- | --- |
| `lem:invariant` | [Connectivity](../lean/HeadComponents/Connectivity.lean) | `local_taxa` |
| `lem:invariant` | [Connectivity](../lean/HeadComponents/Connectivity.lean) | `reach_valid_iff` |
| `lem:perm` | [Connectivity](../lean/HeadComponents/Connectivity.lean) | `transfer_left` |
| `lem:perm` | [Connectivity](../lean/HeadComponents/Connectivity.lean) | `swap_top_left` |
| `lem:perm` | [Connectivity](../lean/HeadComponents/Connectivity.lean) | `side_perm` |
| `lem:perm` | [Connectivity](../lean/HeadComponents/Connectivity.lean) | `packed_perm` |
| `lem:flatten` | [Connectivity](../lean/HeadComponents/Connectivity.lean) | `flatten_core` |
| `thm:core` | [Connectivity](../lean/HeadComponents/Connectivity.lean) | `core_connected_iff` |
| `thm:main` | [Exterior](../lean/HeadComponents/Exterior.lean) | `Tree.iso_taxa` |
| `thm:main` | [Exterior](../lean/HeadComponents/Exterior.lean) | `Network.connected_iff` |
| `thm:main` | [Exterior](../lean/HeadComponents/Exterior.lean) | `Network.connected_preserves_taxa` |
| `cor:test` | [Exterior](../lean/HeadComponents/Exterior.lean) | `Network.signature_test_correct` |
| `thm:radius` | [Literal](../lean/HeadComponents/Literal.lean) | `Literal.head_target_exhaustion` |
| `thm:surgery` | [Literal](../lean/HeadComponents/Literal.lean) | `Literal.reuse_injective` |
| `thm:surgery` | [Literal](../lean/HeadComponents/Literal.lean) | `Literal.reuse_range` |
| `thm:surgery` | [Literal](../lean/HeadComponents/Literal.lean) | `Literal.literal_rewire_eq` |
| `lem:root` | [Literal](../lean/HeadComponents/Literal.lean) | `Literal.Rooted.root_reaches` |
| `thm:realization` | [Literal](../lean/HeadComponents/Literal.lean) | `Literal.Port.split_from_neighborhood` |
| `thm:realization` | [Literal](../lean/HeadComponents/Literal.lean) | `Literal.Port.swap_from_neighborhood` |
| `thm:realization` | [Literal](../lean/HeadComponents/Literal.lean) | `Literal.Port.split_degrees` |
| `thm:realization` | [Literal](../lean/HeadComponents/Literal.lean) | `Literal.Port.swap_degrees` |
| `thm:realization` | [Literal](../lean/HeadComponents/Literal.lean) | `Literal.Port.split_exterior` |
| `thm:realization` | [Literal](../lean/HeadComponents/Literal.lean) | `Literal.Port.swap_exterior` |
| `lem:precedence` | [Literal](../lean/HeadComponents/Literal.lean) | `Literal.precedence_iff` |
| `thm:swap` | [Literal](../lean/HeadComponents/Literal.lean) | `Literal.Port.swap_iff_no_path` |

Lean proves the classification in cycle coordinates, root reachability, the exact radius and surgery rules, split realization, the precedence criterion and both directions of the raw swap test. Graph decomposition, the isomorphism correspondence and the Python implementation are on paper.
