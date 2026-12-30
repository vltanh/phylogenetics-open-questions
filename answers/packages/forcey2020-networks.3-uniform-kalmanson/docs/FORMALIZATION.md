# Correspondence between the paper and Lean

The [paper](paper.tex) and the [formalization manifest](../lean/palomar/ResistanceKalmanson/formalization.yaml) identify results by theorem label. The [Challenge](../lean/palomar/ResistanceKalmanson/Challenge.lean) imports definitions and the [Solution](../lean/palomar/ResistanceKalmanson/Solution.lean) applies the declarations below. The [reference check](../checks/check_routes.py) uses the direct dependencies of these proofs.

| Paper result | Proof source | Declaration |
| --- | --- | --- |
| `lem:completion` | [Graph](../lean/ResistanceKalmanson/Graph.lean) | `extend_connected_pair` |
| `lem:bridge` | [Graph](../lean/ResistanceKalmanson/Graph.lean) | `linkage_iff_crossingForest` |
| `prop:slack` | [Forest](../lean/ResistanceKalmanson/Forest.lean) | `resistance_slack` |
| `prop:slack` | [Forest](../lean/ResistanceKalmanson/Forest.lean) | `resistance_slack_second` |
| `prop:slack` | [Forest](../lean/ResistanceKalmanson/Forest.lean) | `fixed_weight_criterion` |
| `lem:count` | [Forest](../lean/ResistanceKalmanson/Forest.lean) | `twoForests_card_le` |
| `thm:witness` | [Main](../lean/ResistanceKalmanson/Main.lean) | `crossing_forest_witness` |
| `thm:main` | [Main](../lean/ResistanceKalmanson/Main.lean) | `uniform_quartet_iff` |
| `thm:main` | [Main](../lean/ResistanceKalmanson/Main.lean) | `uniform_order_iff` |
| `cor:finite` | [Main](../lean/ResistanceKalmanson/Main.lean) | `finite_test_family` |
| `prop:pendant` | [Main](../lean/ResistanceKalmanson/Main.lean) | `pendant_invariance` |
| `lem:anchor` | [Voltage](../lean/ResistanceKalmanson/Voltage.lean) | `block_circular` |
| `thm:rows` | [Voltage](../lean/ResistanceKalmanson/Voltage.lean) | `voltage_rows_iff` |
| `thm:permute` | [Voltage](../lean/ResistanceKalmanson/Voltage.lean) | `fits_iff` |
| `lem:complement` | [Voltage](../lean/ResistanceKalmanson/Voltage.lean) | `away_iff` |
| `lem:sym` | [Voltage](../lean/ResistanceKalmanson/Voltage.lean) | `resistance_symm` |
| `thm:fixed` | [Voltage](../lean/ResistanceKalmanson/Voltage.lean) | `fixed_rows` |
| `thm:common` | [Voltage](../lean/ResistanceKalmanson/Voltage.lean) | `common_order` |
| `lem:linear` | [Box](../lean/ResistanceKalmanson/Box.lean) | `mass_interpolate` |
| `thm:box` | [Box](../lean/ResistanceKalmanson/Box.lean) | `box_iff` |

Lean proves the voltage rows, anchor reduction, common-order equivalence, box interpolation, forest identities, linkage criterion, rational witness and pendant cancellation. The voltage interpretation of the forest quotient uses classical electrical theory. PQ-tree recognition, cost bounds and Python implementations are outside Lean.
