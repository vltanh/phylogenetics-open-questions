# Correspondence between the paper and Lean

The [paper](paper.tex) and the [formalization manifest](../lean/palomar/CladeLengths/formalization.yaml) identify results by theorem label. The [Challenge](../lean/palomar/CladeLengths/Challenge.lean) imports definitions and the [Solution](../lean/palomar/CladeLengths/Solution.lean) applies the declarations below. The [reference check](../checks/check_routes.py) uses the direct dependencies of these proofs.

| Paper result | Proof source | Declaration |
| --- | --- | --- |
| `lem:limit` | [Boundary](../lean/CladeLengths/Boundary.lean) | `axisForestDist_support` |
| `lem:limit` | [Boundary](../lean/CladeLengths/Boundary.lean) | `boundary_limit` |
| `lem:limit` | [Boundary](../lean/CladeLengths/Boundary.lean) | `axis_limit` |
| `lem:limit` | [Boundary](../lean/CladeLengths/Boundary.lean) | `axis_law` |
| `lem:limit` | [Boundary](../lean/CladeLengths/Boundary.lean) | `clade_limit` |
| `lem:triple` | [Boundary](../lean/CladeLengths/Boundary.lean) | `isolating_triple` |
| `lem:triple` | [Boundary](../lean/CladeLengths/Boundary.lean) | `clade_upper` |
| `thm:axis` | [Boundary](../lean/CladeLengths/Boundary.lean) | `boundary_clade` |
| `lem:extension` | [Inverse](../lean/CladeLengths/Inverse.lean) | `smooth_extension` |
| `thm:derivative` | [Inverse](../lean/CladeLengths/Inverse.lean) | `exact_axis` |
| `thm:derivative` | [Inverse](../lean/CladeLengths/Inverse.lean) | `exact_origin` |
| `thm:derivative` | [Inverse](../lean/CladeLengths/Inverse.lean) | `strict_derivative` |
| `thm:stability` | [Inverse](../lean/CladeLengths/Inverse.lean) | `local_bounds` |
| `thm:stability` | [Inverse](../lean/CladeLengths/Inverse.lean) | `global_lower` |
| `thm:stability` | [Inverse](../lean/CladeLengths/Inverse.lean) | `long_edge_bound` |
| `thm:recovery` | [Inverse](../lean/CladeLengths/Inverse.lean) | `recovery` |

Lean checks the finite-forest MSC limit and support, the isolated triple, the axis formula, the polynomial extension, the strict derivative, the uniform bound and the arbitrary-topology comparison. The examples and numerical tests are supplementary.
