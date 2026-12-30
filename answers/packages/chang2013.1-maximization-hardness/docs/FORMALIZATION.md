# Formalization map

The [statement table](theorem-map.tsv) pairs labels in the [paper](paper.pdf) with [Challenge targets](../lean/palomar/TripletMax/Challenge.lean). The [route table](paper_routes.tsv) records the results cited inside their proofs. The [route checker](../checks/check_routes.py) compares these with dependencies derived from the Lean declarations. A label may group the score identity, boundary cases and threshold variants of one mathematical argument.

## Model

* [Tree and triplet definitions](../lean/TripletMax/Defs.lean) use ordered forks and natural-number labels. A candidate has disjoint child label sets at every fork. Its least common ancestor is a Boolean address, and the labels of a query are strictly increasing before the resolution is chosen. Multiplicities enter through lists.
* [Reconciliation](../lean/TripletMax/CostDefs.lean) evaluates duplications and child-image path lengths on a full tree. The loss debit is twice the number of gene forks. Repeated gene labels are allowed. The minus-method statements are for single-copy rooted triplets, with restriction by projected clusters. The special RF distance on a triplet uses canonical labels. The general RF definition computes the symmetric difference on the actual taxa.
* [Graph thresholds](../lean/TripletMax/CutDefs.lean) use loopless edge lists, including repeated edges. The pair construction includes singleton genes. [Completion](../lean/TripletMax/FullDefs.lean) uses a fixed ordering of every missing taxon and a fresh natural-number label per edge key for the duplication profile. The guarded profile has repeated complete pairs. The [caterpillar predicate](../lean/TripletMax/CombDefs.lean) requires a leaf child at every fork. The order position in `earlier` starts at zero and `sumPosition` adds one for each edge.
* [Clade prices](../lean/TripletMax/CladeDefs.lean) include the root when internal. [Unit paths](../lean/TripletMax/PathDefs.lean) have zero price at strict interior states. The [table](../lean/TripletMax/SparseDefs.lean) uses the compressed path count. `Priced` specifies the support of a nonnegative integer price function. `costs_exact` proves the offer recurrence for the concrete recursion. `anchor_every` bounds all candidate trees through rotations. `maxrf_exact` proves both attainment and optimality, including the singleton case.

## Scope

The source hardness theorems and the general one-third agreement estimate are external. The [common-cherry proof](../lean/TripletMax/Common.lean) gives a caterpillar attaining at least half the observations by opposing the label orders. The statements for mixtures cover fixed nonnegative integral weights, with rational approximation arithmetic. The paper explains clearing denominators, polynomial input and certificate bounds, memoization, bit complexity and witness recovery. Counting optimal trees is outside the optimization result.

[Independent tests](../checks/test_profiles.py) evaluate tree paths directly and compare exhaustive optima, guard deficits, split weights and RF witnesses. The [executable Lean examples](../lean/scripts/RunExamples.lean) provide a cross-check of these calculations. The Python programs do not enter the formal proofs.

## Correspondence

| Paper label | Target | Proof module | Content |
|---|---|---|---|
| `lem:addresses` | `lca_nontrivial_ne_leaf` | [TreeBridge](../lean/TripletMax/TreeBridge.lean) | A multi-label LCA is distinct from each included leaf. |
| `lem:addresses` | `lca_trichotomy` | [TreeBridge](../lean/TripletMax/TreeBridge.lean) | Exactly one pair has an LCA below the triplet root. |
| `lem:addresses` | `depth_count` | [Costs](../lean/TripletMax/Costs.lean) | LCA depths count containing clusters. |
| `lem:addresses` | `separated_iff` | [Costs](../lean/TripletMax/Costs.lean) | Cluster separation characterizes distinct nested LCA images. |
| `lem:cost` | `reconciliation_identity` | [Costs](../lean/TripletMax/Costs.lean) | The shifted reconciliation score is a sum of local utilities. |
| `lem:cost` | `rf_family` | [Minus](../lean/TripletMax/Minus.lean) | The RF event score is the sum of cluster distances. |
| `lem:triplet` | `dup_eq_mismatch` | [TreeBridge](../lean/TripletMax/TreeBridge.lean) | The LCA duplication score is the disagreement bit. |
| `lem:triplet` | `tinyRF_eq` | [TreeBridge](../lean/TripletMax/TreeBridge.lean) | Rooted RF on named triplets. |
| `lem:triplet` | `rf_eq_twice_dup` | [TreeBridge](../lean/TripletMax/TreeBridge.lean) | RF is twice the duplication score on a triplet. |
| `lem:triplet` | `pruned_triplet` | [Triples](../lean/TripletMax/Triples.lean) | The projected cluster set realizes the induced resolution. |
| `lem:triplet` | `local_table` | [Triples](../lean/TripletMax/Triples.lean) | The restricted event scores have an affine disagreement table. |
| `lem:profile` | `complement_length` | [Main](../lean/TripletMax/Main.lean) | The profile length doubles. |
| `lem:profile` | `complement_usedTaxa` | [Main](../lean/TripletMax/Main.lean) | The label union is preserved. |
| `lem:profile` | `complement_taxa_predicate` | [Main](../lean/TripletMax/Main.lean) | Triple predicates are preserved and reflected. |
| `lem:profile` | `common_taxon_preserved` | [Main](../lean/TripletMax/Main.lean) | A common taxon is preserved. |
| `lem:profile` | `complement_block_count` | [Main](../lean/TripletMax/Main.lean) | The multiplicity of each taxon triple doubles. |
| `lem:profile` | `complement_dup_score` | [Main](../lean/TripletMax/Main.lean) | The complementary duplication score is length plus agreement. |
| `lem:profile` | `complement_rf_score` | [Main](../lean/TripletMax/Main.lean) | The complementary RF score is twice length plus twice agreement. |
| `lem:profile` | `genes_union` | [Minus](../lean/TripletMax/Minus.lean) | The explicit gene trees realize the specified taxon union. |
| `lem:profile` | `direct_dup` | [Minus](../lean/TripletMax/Minus.lean) | The full species tree gives the same duplication identity. |
| `lem:profile` | `minus_score` | [Minus](../lean/TripletMax/Minus.lean) | Affine transformation of all restricted scores. |
| `thm:minus` | `dup_decision_reduction` | [Main](../lean/TripletMax/Main.lean) | Duplication threshold equivalence. |
| `thm:minus` | `rf_decision_reduction` | [Main](../lean/TripletMax/Main.lean) | RF threshold equivalence. |
| `thm:minus` | `restricted_dup_decision_reduction` | [Main](../lean/TripletMax/Main.lean) | Duplication equivalence within any candidate class. |
| `thm:minus` | `restricted_rf_decision_reduction` | [Main](../lean/TripletMax/Main.lean) | RF equivalence within any candidate class. |
| `thm:minus` | `minus_decision` | [Minus](../lean/TripletMax/Minus.lean) | Every restricted score preserves the decision witness. |
| `cor:mixtures` | `dup_order_iff` | [Main](../lean/TripletMax/Main.lean) | Duplication preserves the complete score order. |
| `cor:mixtures` | `exact_dup_gap` | [Main](../lean/TripletMax/Main.lean) | Exact duplication gap. |
| `cor:mixtures` | `combined_score` | [Main](../lean/TripletMax/Main.lean) | Weighted sum of duplication and RF. |
| `cor:mixtures` | `combined_order_iff` | [Main](../lean/TripletMax/Main.lean) | Every nonzero nonnegative combination preserves the score order. |
| `cor:mixtures` | `mixed_minus` | [Minus](../lean/TripletMax/Minus.lean) | Weighted sum of restricted scores. |
| `lem:errors` | `l_reduction_bounds_general` | [Main](../lean/TripletMax/Main.lean) | Duplication scale and gap under a general agreement bound. |
| `lem:errors` | `approximation_transfer_general` | [Main](../lean/TripletMax/Main.lean) | Rational relative error transfer. |
| `lem:errors` | `l_reduction_bounds` | [Main](../lean/TripletMax/Main.lean) | Duplication scale from a third of the profile. |
| `lem:errors` | `approximation_transfer` | [Main](../lean/TripletMax/Main.lean) | Relative error transfer from a third of the profile. |
| `lem:errors` | `minus_scaled` | [Minus](../lean/TripletMax/Minus.lean) | Scale bound for arbitrary restricted scores. |
| `lem:errors` | `minus_gap` | [Minus](../lean/TripletMax/Minus.lean) | Gap transfer for arbitrary restricted scores. |
| `lem:errors` | `affine_error` | [Minus](../lean/TripletMax/Minus.lean) | Rational relative error transfer for any nonnegative affine mixture. |
| `thm:pairs` | `cut_identity` | [CutPrice](../lean/TripletMax/CutPrice.lean) | A pair profile sums the cut weights along the species tree. |
| `thm:pairs` | `input_union` | [Cuts](../lean/TripletMax/Cuts.lean) | The singleton genes realize the full host label set. |
| `thm:pairs` | `cut_threshold` | [Cuts](../lean/TripletMax/Cuts.lean) | Unpruned threshold equivalence for pairs and singleton genes. |
| `lem:complete` | `complete_coal` | [Fill](../lean/TripletMax/Fill.lean) | Telescoping identity for complete single-copy input. |
| `lem:complete` | `branch_bound` | [Branches](../lean/TripletMax/Branches.lean) | Upper bounds for a completed triple. |
| `lem:complete` | `branch_equal` | [Branches](../lean/TripletMax/Branches.lean) | Equality for a triple spanning the species root. |
| `lem:complete` | `pair_bound` | [Branches](../lean/TripletMax/Branches.lean) | Upper bounds for a completed pair. |
| `lem:complete` | `pair_equal` | [Branches](../lean/TripletMax/Branches.lean) | Equality for a pair spanning the species root. |
| `thm:dup` | `duplicate_combs` | [Comb](../lean/TripletMax/Comb.lean) | The cut profile comprises complete caterpillar gene trees. |
| `thm:dup` | `complete_dup_decision` | [DupFull](../lean/TripletMax/DupFull.lean) | Exact cut threshold on complete duplication profiles. |
| `lem:order` | `depth_order` | [Order](../lean/TripletMax/Order.lean) | Maximum external path length and the induced order. |
| `lem:order` | `optimal_comb` | [Comb](../lean/TripletMax/Comb.lean) | Equality characterizes caterpillars. |
| `lem:order` | `order_exists` | [Order](../lean/TripletMax/Order.lean) | Realization of an arbitrary label order. |
| `cor:anchored` | `anchored_half` | [Common](../lean/TripletMax/Common.lean) | A rooted caterpillar displays at least half of a profile with a common cherry taxon. |
| `lem:guard` | `require_order` | [Guard](../lean/TripletMax/Guard.lean) | Passing the threshold forces a maximum-depth order starting at the marker. |
| `lem:guard` | `fixed_profile` | [Guard](../lean/TripletMax/Guard.lean) | The deficit equals the sum of first endpoint positions. |
| `thm:cover` | `guarded_combs` | [Comb](../lean/TripletMax/Comb.lean) | The guarded profile comprises complete caterpillar gene trees. |
| `thm:cover` | `complete_decision` | [Guard](../lean/TripletMax/Guard.lean) | Minimum sum vertex cover threshold on complete gene trees. |
| `thm:cover` | `comb_decision` | [Comb](../lean/TripletMax/Comb.lean) | The threshold equivalence holds with caterpillar candidates. |
| `lem:price` | `full_rf_price` | [Clades](../lean/TripletMax/Clades.lean) | RF maximization is internal cluster price minimization. |
| `lem:paths` | `path_partition` | [Paths](../lean/TripletMax/Paths.lean) | Last positive interior cluster decomposition. |
| `lem:paths` | `clear_count` | [Sparse](../lean/TripletMax/Sparse.lean) | The compressed path recurrence counts safe extensions. |
| `lem:table` | `state_bound` | [Sparse](../lean/TripletMax/Sparse.lean) | Quadratic support bound. |
| `lem:table` | `costs_exact` | [Sparse](../lean/TripletMax/Sparse.lean) | The tabulation realizes the offer recurrence. |
| `lem:table` | `table_realized` | [Optimal](../lean/TripletMax/Optimal.lean) | Every represented value is attained by a tree. |
| `lem:rotation` | `split_states` | [Optimal](../lean/TripletMax/Optimal.lean) | Obstructed rotations give represented splits. |
| `lem:rotation` | `anchor_every` | [Optimal](../lean/TripletMax/Optimal.lean) | Every candidate admits a lower bound at a represented state. |
| `thm:rf` | `sparse_minimum` | [Optimal](../lean/TripletMax/Optimal.lean) | Minimum internal price for a finitely supported nonnegative cost. |
| `thm:rf` | `maxrf_exact` | [Optimal](../lean/TripletMax/Optimal.lean) | An optimal species tree attains the tabulated RF score. |
| `thm:rf` | `maxrf_threshold` | [Optimal](../lean/TripletMax/Optimal.lean) | Exact decision from the optimal RF score. |
