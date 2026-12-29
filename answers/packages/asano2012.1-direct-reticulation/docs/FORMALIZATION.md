# Correspondence between the paper and Lean

The [paper](paper.tex) and the [formalization manifest](../lean/palomar/DirectRF/formalization.yaml) identify results by theorem label. The [Challenge](../lean/palomar/DirectRF/Challenge.lean) imports definitions and the [Solution](../lean/palomar/DirectRF/Solution.lean) applies the declarations below. The [reference check](../checks/check_routes.py) uses the direct dependencies of these proofs.

| Paper result | Proof source | Declaration |
| --- | --- | --- |
| `shape` | [Forest](../lean/DirectRF/Forest.lean) | `entry` |
| `shape` | [Forest](../lean/DirectRF/Forest.lean) | `inside` |
| `cert` | [Forest](../lean/DirectRF/Forest.lean) | `propagate` |
| `cert` | [Forest](../lean/DirectRF/Forest.lean) | `certificate` |
| `marks` | [Mark](../lean/DirectRF/Mark.lean) | `marks` |
| `marks` | [Mark](../lean/DirectRF/Mark.lean) | `marked` |
| `marks` | [Distance](../lean/DirectRF/Distance.lean) | `discard` |
| `keys` | [Mark](../lean/DirectRF/Mark.lean) | `unique` |
| `keys` | [Mark](../lean/DirectRF/Mark.lean) | `away` |
| `keys` | [Compare](../lean/DirectRF/Compare.lean) | `expand` |
| `keys` | [Compare](../lean/DirectRF/Compare.lean) | `interval` |
| `keys` | [Compare](../lean/DirectRF/Compare.lean) | `compare` |
| `agg` | [Distance](../lean/DirectRF/Distance.lean) | `multiplicity` |
| `agg` | [Joint](../lean/DirectRF/Joint.lean) | `total_overlap` |
| `agg` | [Distance](../lean/DirectRF/Distance.lean) | `distance` |
| `refine` | [Distance](../lean/DirectRF/Distance.lean) | `refine` |
| `trip` | [Joint](../lean/DirectRF/Joint.lean) | `paired_key` |
| `trip` | [Joint](../lean/DirectRF/Joint.lean) | `eligibility` |
| `trip` | [Joint](../lean/DirectRF/Joint.lean) | `strict_pair` |
| `ov` | [Distance](../lean/DirectRF/Distance.lean) | `orthogonal` |
| `ov` | [Reduction](../lean/DirectRF/Reduction.lean) | `test_path` |
| `ov` | [Reduction](../lean/DirectRF/Reduction.lean) | `test_orthogonal` |

Lean checks reachability within the cut forest, scan certificates under the parent and scan-order conditions, split detection, interval moments, key comparison, total overlap, strict-set pairing, charge preservation and the paths in the Orthogonal Vectors gadget. The paper constructs the certificates, interprets the dominator trees and derives the graph sizes and time bounds.
