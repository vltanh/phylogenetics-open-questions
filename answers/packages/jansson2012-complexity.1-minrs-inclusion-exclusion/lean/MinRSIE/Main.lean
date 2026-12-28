import MinRSIE.Bounds

/-!
The main public API is:
* `degree_rigidity`
* `signedPolynomial_eq_covers`
* `coefficient_eq_count`
* `coefficient_pos_iff`
* `algebraicCosts_eq_feasibleCosts`
* `witness_split_iff`
* `component_card_bound`
* `componentWork_bound`
* `permittedBlocks_full_iff`

These prove the new weighted-partition calculation and exact finite work bound.
The published equivalence between a compatible rooted-triplet problem and its
component-partition recurrence is cited in the paper rather than re-formalized.
No claim that the Python interpreter or its running time is verified is made.
-/
