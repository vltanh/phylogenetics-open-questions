# Correspondence between the paper and Lean

The [paper](paper.tex) and the [formalization manifest](../lean/palomar/GalledPlanarity/formalization.yaml) identify results by theorem label. The [Challenge](../lean/palomar/GalledPlanarity/Challenge.lean) imports definitions and the [Solution](../lean/palomar/GalledPlanarity/Solution.lean) applies the declarations below. The [reference check](../checks/check_routes.py) uses the direct dependencies of these proofs.

| Paper result | Proof source | Declaration |
| --- | --- | --- |
| `lem:support` | [Results](../lean/GalledPlanarity/Results.lean) | `treechild_support` |
| `lem:simple` | [Results](../lean/GalledPlanarity/Results.lean) | `family_classes` |
| `lem:simple` | [Results](../lean/GalledPlanarity/Results.lean) | `cone_minor` |
| `lem:roof` | [Grid](../lean/GalledPlanarity/Grid.lean) | `roof_peak` |
| `lem:roof` | [Grid](../lean/GalledPlanarity/Grid.lean) | `above_bounds` |
| `lem:roof` | [Grid](../lean/GalledPlanarity/Grid.lean) | `tilt_margin` |
| `lem:roof` | [Grid](../lean/GalledPlanarity/Grid.lean) | `nested_clearance` |
| `lem:cross` | [Grid](../lean/GalledPlanarity/Grid.lean) | `alternating_cross` |
| `lem:cross` | [Grid](../lean/GalledPlanarity/Grid.lean) | `grid_criterion` |
| `thm:grid` | [Grid](../lean/GalledPlanarity/Grid.lean) | `stalk_clear` |
| `thm:grid` | [Grid](../lean/GalledPlanarity/Grid.lean) | `stalk_unique` |
| `thm:grid` | [Grid](../lean/GalledPlanarity/Grid.lean) | `spoke_unique` |
| `thm:grid` | [Grid](../lean/GalledPlanarity/Grid.lean) | `span_grid` |
| `thm:grid` | [Grid](../lean/GalledPlanarity/Grid.lean) | `donor_tick` |
| `thm:grid` | [Grid](../lean/GalledPlanarity/Grid.lean) | `drawing_criterion` |
| `thm:grid` | [Grid](../lean/GalledPlanarity/Grid.lean) | `drawing_box` |
| `lem:minor` | [Results](../lean/GalledPlanarity/Results.lean) | `padded_minor` |
| `lem:minor` | [Results](../lean/GalledPlanarity/Results.lean) | `padded_acyclic` |
| `thm:pad` | [Padding](../lean/GalledPlanarity/Padding.lean) | `pad_indegree` |
| `thm:pad` | [Padding](../lean/GalledPlanarity/Padding.lean) | `pad_outdegree` |
| `thm:pad` | [Padding](../lean/GalledPlanarity/Padding.lean) | `pad_rooted` |
| `thm:pad` | [Padding](../lean/GalledPlanarity/Padding.lean) | `pad_normal` |
| `thm:pad` | [Padding](../lean/GalledPlanarity/Padding.lean) | `pad_temporal` |
| `thm:pad` | [Padding](../lean/GalledPlanarity/Padding.lean) | `pad_binary` |
| `thm:pad` | [Padding](../lean/GalledPlanarity/Padding.lean) | `padded_classes` |

Lean verifies the graph-indexed family, cone minor, support tree, collision criterion for the grid segments, real coordinate bounds, private-leaf minor, rootedness, normality, temporal assignment, support and binary preservation. The paper identifies the segments with graph arcs, derives the order from an embedding, and proves the topological planarity equivalences, binary refinement, integral coordinates, runtime, treewidth and genus claims.
