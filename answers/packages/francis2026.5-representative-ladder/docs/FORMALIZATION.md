# Correspondence between the paper and Lean

The [paper](paper.tex) and the [formalization manifest](../lean/palomar/RepresentativeLadder/formalization.yaml) identify results by theorem label. The [Challenge](../lean/palomar/RepresentativeLadder/Challenge.lean) imports definitions and the [Solution](../lean/palomar/RepresentativeLadder/Solution.lean) applies the declarations below. The [reference check](../checks/check_routes.py) uses the direct dependencies of these proofs.

| Paper result | Proof source | Declaration |
| --- | --- | --- |
| `lem:mixed` | [Guarded](../lean/RepresentativeLadder/Guarded.lean) | `two_early_one_late` |
| `lem:mixed` | [Guarded](../lean/RepresentativeLadder/Guarded.lean) | `one_early_two_late` |
| `lem:mixed` | [Guarded](../lean/RepresentativeLadder/Guarded.lean) | `late_adjacent_pairs` |
| `thm:fit` | [Verified](../lean/RepresentativeLadder/Verified.lean) | `relabelling_lower_bound` |
| `thm:fit` | [Verified](../lean/RepresentativeLadder/Verified.lean) | `conditional_choice` |
| `lem:anchor` | [Anchors](../lean/RepresentativeLadder/Anchors.lean) | `missing_pair` |
| `lem:fan` | [Fan](../lean/RepresentativeLadder/Fan.lean) | `fan_normal` |
| `lem:fan` | [Fan](../lean/RepresentativeLadder/Fan.lean) | `fan_switch` |
| `lem:fan` | [Fan](../lean/RepresentativeLadder/Fan.lean) | `zone_iff` |
| `lem:fan` | [Fan](../lean/RepresentativeLadder/Fan.lean) | `fan_shows` |
| `lem:fan` | [Fan](../lean/RepresentativeLadder/Fan.lean) | `fan_exact` |
| `lem:fan` | [Fan](../lean/RepresentativeLadder/Fan.lean) | `choose_ports` |
| `thm:main` | [Optimal](../lean/RepresentativeLadder/Optimal.lean) | `pair_bound` |
| `thm:main` | [Optimal](../lean/RepresentativeLadder/Optimal.lean) | `fan_score` |
| `thm:main` | [Optimal](../lean/RepresentativeLadder/Optimal.lean) | `pair_minimum` |
| `thm:main` | [Optimal](../lean/RepresentativeLadder/Optimal.lean) | `pair_mass` |
| `thm:main` | [Optimal](../lean/RepresentativeLadder/Optimal.lean) | `mean_bound` |
| `thm:main` | [Optimal](../lean/RepresentativeLadder/Optimal.lean) | `optimal_at` |
| `thm:main` | [Optimal](../lean/RepresentativeLadder/Optimal.lean) | `optimal_exists` |
| `thm:main` | [Optimal](../lean/RepresentativeLadder/Optimal.lean) | `coverage_iff` |
| `thm:main` | [Optimal](../lean/RepresentativeLadder/Optimal.lean) | `sharp_when_uniform` |
| `thm:groups` | [Groups](../lean/RepresentativeLadder/Groups.lean) | `group_switch` |
| `thm:groups` | [Groups](../lean/RepresentativeLadder/Groups.lean) | `collisions` |
| `thm:groups` | [Groups](../lean/RepresentativeLadder/Groups.lean) | `cap_bound` |
| `thm:groups` | [Groups](../lean/RepresentativeLadder/Groups.lean) | `grouped_count` |

Lean verifies the missing pair for arbitrary binary normal networks, the fan and its exact weighted optimum, the coverage criterion and sharpness, contracted switching and cap arithmetic, guarded switching witnesses and weighted relabelling. Weights use cleared denominators. Pendant substitution, counting the classes of triples, guarded ladder normality, asymptotics, complexity and the Python implementation are outside the kernel proof.
