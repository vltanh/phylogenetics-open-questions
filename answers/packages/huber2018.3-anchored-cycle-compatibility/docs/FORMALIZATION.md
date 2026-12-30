# Statement and proof map

[Manuscript](paper.pdf) · [TeX source](paper.tex) · [Comparator statements](../lean/palomar/AnchoredCycle/Challenge.lean) · [Verification](../SUBMISSION.md)

## Undirected level-1 quarnets

The [quarnet definitions](../lean/AnchoredCycle/Defs.lean) store four-cycles by their adjacency pairs. A cut row has an unordered pair of sides with triangle flags. The [window model](../lean/AnchoredCycle/WindowDefs.lean) gives the candidate list, triple test, observed domains, legal dense tables and tree coverage condition. The [branching algorithm](../lean/AnchoredCycle/SearchDefs.lean) is polymorphic in its variables and tests. The [closure routine](../lean/AnchoredCycle/ForcedDefs.lean) tests each candidate for forced membership. Its graph interpretation uses the dense characterization in [Huber et al., Theorem 4](https://doi.org/10.1007/s11538-018-0450-2).

## Anchored cycles and local obstructions

The [recursive cacti](../lean/AnchoredCycle/Defs.lean) have a distinguished parent port and children at the other ports. The anchor is implicit. The paper relates display to literal paths and suppression. The [subset recursion](../lean/AnchoredCycle/OptDefs.lean) returns the maximizing order and rational score. Its compatibility test requires strictly positive weights. The Python solver uses the number of satisfied rows to break ties.

The [color construction](../lean/AnchoredCycle/GirthDefs.lean) supplies sparse families with no short reduced walk. The [order definitions](../lean/AnchoredCycle/OrderDefs.lean) use strict rational ranks and circular alternation. In the [bounded-premise statement](../lean/AnchoredCycle/BarrierDefs.lean), the anchor has label `none` and every other label has the form `some i`. Realization and the absence of further cycles are witnessed by orders. The graph interpretation of alternation and the absence of cut rows in a single cycle are in the paper.

## Declarations

The target names are in `AnchoredCycleChallenge`. The [machine-readable map](theorem-map.tsv) includes the fully qualified library and Comparator names.

| Paper label | Comparator theorem | Lean source | Interpretation |
| --- | --- | --- | --- |
| `lem:windows` | `legal_iff_windows` | [Windows](../lean/AnchoredCycle/Windows.lean) | Local rules and consistency have witnesses on at most five taxa. |
| `lem:choices` | `deck_length` | [Choices](../lean/AnchoredCycle/Choices.lean) | Each four-set has a list of fifteen candidates. |
| `lem:choices` | `option_support` | [Choices](../lean/AnchoredCycle/Choices.lean) | Every candidate has the specified support. |
| `lem:choices` | `choice_iff` | [Choices](../lean/AnchoredCycle/Choices.lean) | Filtering domains enforces every observation. |
| `lem:choices` | `rows_restrict` | [Choices](../lean/AnchoredCycle/Choices.lean) | Restricting to the smaller set selects its rows. |
| `lem:choose` | `chooseAny_spec` | [Search](../lean/AnchoredCycle/Search.lean) | Enumeration fills exactly the free variables. |
| `thm:join` | `solve_spec` | [Search](../lean/AnchoredCycle/Search.lean) | Branching on shared variables gives exact simultaneous feasibility. |
| `thm:join` | `cache_key` | [Search](../lean/AnchoredCycle/Search.lean) | Only fixed values inside the subtree affect its result. |
| `lem:scope` | `covers_slots` | [Inference](../lean/AnchoredCycle/Inference.lean) | Every support occurs in the plan. |
| `lem:scope` | `test_local` | [Inference](../lean/AnchoredCycle/Inference.lean) | Each test reads its own panel of supports. |
| `lem:scope` | `legal_meets` | [Inference](../lean/AnchoredCycle/Inference.lean) | Local tests enforce the global dense conditions. |
| `thm:infer` | `run_spec` | [Inference](../lean/AnchoredCycle/Inference.lean) | The solver decides existence of a dense completion. |
| `thm:infer` | `mandatory_spec` | [Inference](../lean/AnchoredCycle/Inference.lean) | Forbidding a candidate detects logical consequence. |
| `thm:closure` | `mem_closure` | [Forced](../lean/AnchoredCycle/Forced.lean) | Membership is consequence in all dense completions. |
| `thm:closure` | `closure_contains` | [Forced](../lean/AnchoredCycle/Forced.lean) | The closure retains its input. |
| `thm:closure` | `closure_mono` | [Forced](../lean/AnchoredCycle/Forced.lean) | Adding observations preserves every consequence. |
| `thm:closure` | `closure_models` | [Forced](../lean/AnchoredCycle/Forced.lean) | Closure preserves all completions. |
| `thm:closure` | `closure_idempotent` | [Forced](../lean/AnchoredCycle/Forced.lean) | Closure is idempotent. |
| `thm:closure` | `infer_none` | [Forced](../lean/AnchoredCycle/Forced.lean) | Incompatibility returns failure. |
| `thm:closure` | `infer_some` | [Forced](../lean/AnchoredCycle/Forced.lean) | Compatible input returns the intersection of completions. |
| `thm:normal` | `displayed_implies_between` | [NormalForm](../lean/AnchoredCycle/NormalForm.lean) | The frontier preserves all displayed anchored cycles. |
| `thm:normal` | `singleCycle_displays_iff` | [NormalForm](../lean/AnchoredCycle/NormalForm.lean) | The circle of an order realizes exactly its Betweenness constraints. |
| `thm:normal` | `single_cycle_normal_form` | [NormalForm](../lean/AnchoredCycle/NormalForm.lean) | One cycle suffices for all displayed anchored four-cycles. |
| `cor:bet` | `compatibility_iff_betweenness` | [NormalForm](../lean/AnchoredCycle/NormalForm.lean) | Compatibility is equivalent to Betweenness. |
| `thm:weighted` | `networkScore_le_frontier` | [NormalForm](../lean/AnchoredCycle/NormalForm.lean) | Reading the frontier cannot reduce nonnegative score. |
| `thm:weighted` | `singleCycle_score` | [NormalForm](../lean/AnchoredCycle/NormalForm.lean) | The cycle built from an order has its score. |
| `thm:weighted` | `weighted_threshold_equivalence` | [NormalForm](../lean/AnchoredCycle/NormalForm.lean) | Every achievable threshold is preserved. |
| `lem:gain` | `credit_append` | [Gain](../lean/AnchoredCycle/Gain.lean) | Each appended taxon earns the weights separated at its middle. |
| `lem:gain` | `credit_full` | [Gain](../lean/AnchoredCycle/Gain.lean) | At a full order accumulated credit equals the score. |
| `thm:dp` | `solve_optimal` | [Optimize](../lean/AnchoredCycle/Optimize.lean) | The recurrence returns a maximizing prefix and score. |
| `thm:dp` | `network_optimum` | [Optimize](../lean/AnchoredCycle/Optimize.lean) | At the full set the returned single cycle maximizes the network score. |
| `thm:dp` | `decision` | [Optimize](../lean/AnchoredCycle/Optimize.lean) | For positive weights full score is equivalent to compatibility. |
| `lem:closed` | `sparse_support_closed` | [Obstruction](../lean/AnchoredCycle/Obstruction.lean) | Pairwise overlaps of at most two taxa preclude CL3. |
| `lem:closed` | `lift_closed_iff` | [Obstruction](../lean/AnchoredCycle/Obstruction.lean) | On cycle input full rule closure reduces to CL3. |
| `thm:fano` | `fano_support_injective` | [Obstruction](../lean/AnchoredCycle/Obstruction.lean) | The Fano supports are distinct. |
| `thm:fano` | `fano_support_intersection` | [Obstruction](../lean/AnchoredCycle/Obstruction.lean) | Two Fano rows overlap at the anchor and one further taxon. |
| `thm:fano` | `fano_size` | [Obstruction](../lean/AnchoredCycle/Obstruction.lean) | The family has seven rows. |
| `thm:fano` | `fano_all_rules_closed` | [Obstruction](../lean/AnchoredCycle/Obstruction.lean) | The Fano rows trigger no new conclusion. |
| `lem:extreme` | `head_not_between` | [Obstruction](../lean/AnchoredCycle/Obstruction.lean) | The first label in an order cannot serve as a middle. |
| `thm:five` | `fano_no_network` | [Obstruction](../lean/AnchoredCycle/Obstruction.lean) | Every network violates a Fano constraint. |
| `thm:five` | `fano_exact_maximum` | [Obstruction](../lean/AnchoredCycle/Obstruction.lean) | A concrete order attains the optimum five. |
| `thm:five` | `fano_network_exact_maximum` | [Obstruction](../lean/AnchoredCycle/Obstruction.lean) | The network optimum is five. |
| `lem:girth` | `numbered_safe` | [Girth](../lean/AnchoredCycle/Girth.lean) | Finite involutions have no short reduced closed walk. |
| `lem:escape` | `escape_exists` | [Escape](../lean/AnchoredCycle/Escape.lean) | A small family has a row sharing at most one label. |
| `lem:private` | `private_lower` | [Private](../lean/AnchoredCycle/Private.lean) | Private labels outnumber rows by at least two. |
| `lem:private` | `hit_once` | [Private](../lean/AnchoredCycle/Private.lean) | Distinct triples meet in at most one label. |
| `lem:rank` | `order_of_fit` | [Ranks](../lean/AnchoredCycle/Ranks.lean) | Injective rational ranks linearize with the same middle choices. |
| `lem:repair` | `repair` | [Repair](../lean/AnchoredCycle/Repair.lean) | Moving a private label realizes an extra row. |
| `lem:repair` | `protect` | [Repair](../lean/AnchoredCycle/Repair.lean) | Repair preserves the order of protected labels. |
| `lem:repair` | `local_fit` | [Repair](../lean/AnchoredCycle/Repair.lean) | Every small subfamily has a rational realization. |
| `lem:anchor` | `anchored_consequence` | [Anchored](../lean/AnchoredCycle/Anchored.lean) | Every forced anchored cycle is a premise. |
| `lem:swap` | `breaks_ordered` | [Swap](../lean/AnchoredCycle/Swap.lean) | Moving a free label past an endpoint changes the circular order. |
| `lem:swap` | `breaks_swapped` | [Swap](../lean/AnchoredCycle/Swap.lean) | Swapping neighboring labels in different rows changes the circular order. |
| `lem:swap` | `avoid_pair` | [Unanchored](../lean/AnchoredCycle/Unanchored.lean) | The residual pair of rows avoids any requested circular order. |
| `lem:unanchored` | `unanchored_counterexample` | [Unanchored](../lean/AnchoredCycle/Unanchored.lean) | Every unanchored cycle has a single-cycle counterexample. |
| `thm:barrier` | `impossible` | [Barrier](../lean/AnchoredCycle/Barrier.lean) | The full system is incompatible. |
| `thm:barrier` | `bounded_premises` | [Barrier](../lean/AnchoredCycle/Barrier.lean) | Small subfamilies have completions and give no new atomic consequence. |
| `thm:barrier` | `no_bounded_rules` | [Barrier](../lean/AnchoredCycle/Barrier.lean) | Every premise bound has a finite counterexample. |
