# Formalization map

The [statement table](theorem-map.tsv) pairs labels in the [paper](paper.pdf) with [Challenge targets](../lean/palomar/FitchEditing/Challenge.lean). The [route table](paper_routes.tsv) records the results cited inside their proofs. The [route checker](../checks/check_routes.py) compares these with dependencies derived from the Lean declarations. A label may group the construction, bounds and threshold variants of one mathematical argument.

## Model

* [Cotree and binary-tree definitions](../lean/FitchEditing/Defs.lean) use an inductive shape and typed leaves. A shape is nonempty. Labellings are equivalences to the input vertex type. A parallel fork has no cross arcs, a series fork has both directions and an ordered fork has one direction. The Fitch restriction applies recursively and forbids series forks in the sending child of a one-way join.
* [Address and permutation definitions](../lean/FitchEditing/ModelDefs.lean) give a literal marked-prefix relation, total edit charge, insertion and deletion prices and labelled ranking costs. The [code construction](../lean/FitchEditing/Decode.lean) produces witnesses on the same leaf labels. A position assignment is a permutation onto the finite ordinal of the input size. Empty inputs admit a marked-address witness and a permutation at zero cost.
* [Rounding](../lean/FitchEditing/Main.lean) preserves the shape and labels. The cost lemma counts both changed directions on a reversal. The [budget results](../lean/FitchEditing/Editing.lean) identify the least sum and least maximum with the same optimum ranking. The arbitrary-cap bounds coincide for equal or adjacent caps.

## Scope

The [paper](paper.pdf) explains unary path suppression, the feedback-set equivalence, the external hardness and approximation premises and polynomial cost accounting. The [independent checks](../checks/verify.py) compare literal edge-marked trees with cotrees, small tournament optima with all orders and weighted prices with [Lean examples](../lean/scripts/RunOrders.lean).

## Correspondence

| Paper label | Target | Proof module | Content |
|---|---|---|---|
| `lem:codes` | `addresses_iff` | [Addresses](../lean/FitchEditing/Addresses.lean) | The marked-address relation is equivalent to a prefix test on vertex codes. |
| `lem:trees` | `binary_coded` | [BinaryCode](../lean/FitchEditing/BinaryCode.lean) | Every marked binary tree admits prefix codes. |
| `lem:trees` | `cotree_coded` | [CotreeCode](../lean/FitchEditing/CotreeCode.lean) | Every Fitch cotree admits prefix codes. |
| `lem:build` | `coded_models` | [Decode](../lean/FitchEditing/Decode.lean) | A nonempty code family has a binary tree and a Fitch cotree with bijective labels. |
| `thm:models` | `models_iff` | [Decode](../lean/FitchEditing/Decode.lean) | Marked addresses, binary edge labels and Fitch cotrees describe the same finite nonempty relations. |
| `lem:comb` | `comb_ordered` | [Main](../lean/FitchEditing/Main.lean) | The comb gives an ordered cotree. |
| `lem:comb` | `marked_comb_explains` | [Main](../lean/FitchEditing/Main.lean) | A marked comb realizes the comb order. |
| `lem:comb` | `comb_leaf_count` | [Main](../lean/FitchEditing/Main.lean) | The comb with n forks has n plus one leaves. |
| `lem:order` | `ordered_noSeries` | [Main](../lean/FitchEditing/Main.lean) | An ordered cotree has no series node. |
| `lem:order` | `ordered_fitch` | [Main](../lean/FitchEditing/Main.lean) | Ordered cotrees satisfy the Fitch restrictions. |
| `lem:order` | `ordered_tournament` | [Main](../lean/FitchEditing/Main.lean) | Ordered cotrees define tournaments. |
| `lem:order` | `ordered_transitive` | [Main](../lean/FitchEditing/Main.lean) | Ordered cotrees are transitive. |
| `lem:positions` | `order_explained` | [Positions](../lean/FitchEditing/Positions.lean) | A permutation order has a marked-address witness. |
| `lem:positions` | `order_cotree` | [Positions](../lean/FitchEditing/Positions.lean) | A nonempty ordering has an ordered cotree on bijectively labelled leaves. |
| `lem:positions` | `ordered_position` | [Positions](../lean/FitchEditing/Positions.lean) | Every ordered cotree with bijective labels gives a permutation. |
| `lem:price` | `back_partition` | [Main](../lean/FitchEditing/Main.lean) | The two backward block sums partition the cross weight. |
| `lem:price` | `editCost_eq_literal` | [Main](../lean/FitchEditing/Main.lean) | The recursive cost counts literal directed edits. |
| `thm:round` | `round_ordered` | [Main](../lean/FitchEditing/Main.lean) | Rounding gives an ordered cotree. |
| `thm:round` | `round_literal_le` | [Main](../lean/FitchEditing/Main.lean) | Rounding does not increase the cost. |
| `lem:double` | `ordered_cost_twice` | [Main](../lean/FitchEditing/Main.lean) | Order cost is twice its backward weight. |
| `lem:double` | `round_feedback_bound` | [Main](../lean/FitchEditing/Main.lean) | The rounded order has backward weight at most half of the original price. |
| `thm:budgets` | `all_budget_equivalence` | [Main](../lean/FitchEditing/Main.lean) | Each cotree class containing the orders has the same thresholds. |
| `thm:budgets` | `optimum_doubles` | [Main](../lean/FitchEditing/Main.lean) | A least ordering cost doubles to the least edit cost. |
| `thm:budgets` | `fitch_edit_iff_ranking` | [Main](../lean/FitchEditing/Main.lean) | The Fitch threshold at twice the ranking budget is exact. |
| `thm:budgets` | `cograph_edit_iff_ranking` | [Main](../lean/FitchEditing/Main.lean) | The directed cograph threshold at twice the ranking budget is exact. |
| `cor:ratio` | `approximation_transfer` | [Main](../lean/FitchEditing/Main.lean) | Rounding preserves each rational approximation factor. |
| `cor:ratio` | `approximation_lift` | [Main](../lean/FitchEditing/Main.lean) | An ordered solution transfers its approximation guarantee to editing. |
| `lem:transport` | `charge_pull` | [Editing](../lean/FitchEditing/Editing.lean) | Bijections preserve the edit bill. |
| `lem:transport` | `backward_equal` | [Editing](../lean/FitchEditing/Editing.lean) | The backward weight equals the reversed input weight of a permutation. |
| `lem:transport` | `ranking_fast` | [Editing](../lean/FitchEditing/Editing.lean) | Ordered cotree and permutation ranking thresholds agree. |
| `lem:transport` | `address_edits` | [Editing](../lean/FitchEditing/Editing.lean) | The cotree threshold is exact for literal tree editing. |
| `thm:total` | `edits_fast` | [Editing](../lean/FitchEditing/Editing.lean) | The total budget threshold is exact for an arbitrary finite tournament. |
| `lem:prices` | `charge_split` | [Editing](../lean/FitchEditing/Editing.lean) | The total cost is the sum of deletion and insertion prices. |
| `lem:prices` | `order_changes` | [Editing](../lean/FitchEditing/Editing.lean) | A permutation pays its backward cost in each operation. |
| `thm:caps` | `caps_upper` | [Editing](../lean/FitchEditing/Editing.lean) | Ranking within the smaller cap suffices. |
| `thm:caps` | `caps_lower` | [Editing](../lean/FitchEditing/Editing.lean) | Feasibility implies a ranking within half the sum of the caps. |
| `thm:caps` | `caps_fast` | [Editing](../lean/FitchEditing/Editing.lean) | Equal deletion and insertion caps give exactly the ranking threshold. |
| `thm:caps` | `balanced_caps` | [Editing](../lean/FitchEditing/Editing.lean) | Adjacent caps give the ranking threshold at their minimum. |
| `thm:attain` | `attained` | [Editing](../lean/FitchEditing/Editing.lean) | An optimal order simultaneously minimizes the sum and the larger of the two prices. |
