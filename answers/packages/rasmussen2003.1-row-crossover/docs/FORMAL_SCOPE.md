# Formal scope

| Manuscript claim | Lean declaration |
| --- | --- |
| Theorem 1. Exactly the row-constant masks preserve raw validity and commute with evaluation normalization for every valid parent pair. They are also exactly the masks preserving stochastic rows for every stochastic parent pair. | `row_mask_characterization` |
| Theorem 1. The complementary mask is row-constant, and both children inherit shared raw and evaluated coordinatewise bounds. | `complementary_masks_and_bounds` |
| Theorem 2. A union-graph path to the greatest trap gives a fixed failing mask and a reachable state without a terminal path. | `reachable_trap_has_counterexample` |
| Theorem 2. Every fixed mask has the terminal path property exactly when the greatest trap is unreachable in the union graph. | `all_masks_end_iff_no_reachable_trap` |
| Theorem 2. Deleting a vertex whose two rows escape preserves all traps inside the candidate set. A stable candidate containing all traps is their greatest member. | `deletion_preserves_traps`, `stable_deletion_is_greatest` |

The Lean support-graph property asks for a terminal path from every reachable state. The manuscript proves its equivalence with almost-sure hitting for finite stochastic chains and analyzes the queue algorithm, mask samplers and runtime. The executable replays test these algorithms on synthetic probability rows.

The standalone Comparator checks the displayed statements against the Solution declarations. The Solution uses the standard axioms audited in `scripts/Audit.lean`.
