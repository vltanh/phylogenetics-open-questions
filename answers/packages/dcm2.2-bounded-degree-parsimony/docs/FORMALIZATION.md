# Formalization map

The [statement table](theorem-map.tsv) pairs labels in the [paper](paper.pdf) with [Challenge targets](../lean/palomar/OPR/Challenge.lean). The [route table](paper_routes.tsv) records the results cited inside their proofs. The [route checker](../checks/check_routes.py) compares these with dependencies derived from the Lean declarations. A label may group the construction, bounds and cases of one mathematical argument.

## Model

* [Tree and character definitions](../lean/OPR/Defs.lean) specify leaf-labelled trees, binary expansions of all child ports, the Fitch recurrence and explicit extensions. An auxiliary root subdivides the edge at the left endpoint. `BTree.Same` permits child swaps and `Skeleton.Refines` permits arbitrary binary three-port expansions. `OPRFeasible` and `BinaryOPRFeasible` quantify over binary refinements and ancestral assignments with changed-edge costs.
* [Graph definitions](../lean/OPR/CutDefs.lean) use a simple edge list with unordered supports, a distinct vertex list of length at least five, and two incidences per sign at each vertex. `cutSize` counts edges with unequal endpoint values. `cut_reduction` takes a threshold between zero and twice the vertex count. `distinct_characters` treats sites as matrix rows. `distinct_taxa` treats sequences as columns.
* [Conditional search](../lean/OPR/ConditionDefs.lean) fixes variables meeting all pairs active together. `searchModes` returns an assignment and its exact objective value. The residual tables use the same positive, negative and neutral order as the unary optimizer. `cover_decision` compares its score with every feasible ancestral witness via the exact budget predicate.
* [Stability](../lean/OPR/Stability.lean) bounds absolute score changes using both argument orders of the one-sided inequality. `approximation` compares the returned score to the cost of any feasible extension, with the denominator cleared. A positive integer `q` gives factor `1+1/q`.

## Scope

The [paper](paper.pdf) identifies graph contractions with port expansions and derives complexity conclusions from classical hardness results, the prism and Euler construction and explicit implementations. It supplies the running times and the approximation scheme deductions. The [independent tests](../checks/verify.py) compare literal matrix scores, cut budgets, selected modes and [executable Lean evaluations](../lean/scripts/RunProfile.lean). The [source audit](SOURCE_AUDIT.md) identifies the assumptions used by each reduction.

## Correspondence

| Paper label | Target | Proof module | Content |
|---|---|---|---|
| `lem:fitch` | `fitch_attached_lower` | [Semantic](../lean/OPR/Semantic.lean) | A prescribed parent state gives a lower bound including the attachment edge. |
| `lem:fitch` | `fitch_attached_attains` | [Semantic](../lean/OPR/Semantic.lean) | The attachment bound is attained. |
| `lem:fitch` | `fitch_isLeast` | [Semantic](../lean/OPR/Semantic.lean) | Fitch computes the attained minimum on a rooted binary tree. |
| `lem:fitch` | `unrooted_fitch_isLeast` | [Semantic](../lean/OPR/Semantic.lean) | Suppression of the auxiliary root preserves the minimum. |
| `lem:fitch` | `ancestral_semantics` | [Claims](../lean/OPR/Claims.lean) | Independent ancestral assignments attain the sum of the site minima. |
| `lem:fitch` | `binary_profile_budget_iff` | [Radius](../lean/OPR/Radius.lean) | The sum of arbitrary binary site scores exactly tests ancestral feasibility. |
| `lem:fitch` | `clause_feasibility` | [Claims](../lean/OPR/Claims.lean) | Clause profiles have the same decision predicate as their binary matrix. |
| `lem:ports` | `valid_shape_classification` | [Structural](../lean/OPR/Structural.lean) | Arbitrary binary expansions of a trichotomy have local modes. |
| `lem:ports` | `tree_refines` | [Structural](../lean/OPR/Structural.lean) | Each assignment of modes constructs a refinement. |
| `lem:ports` | `all_refinements` | [Structural](../lean/OPR/Structural.lean) | Every refinement has a mode representative up to child swaps. |
| `lem:ports` | `refinement_coverage` | [Claims](../lean/OPR/Claims.lean) | Distinct variables allow a single assignment to represent every local choice. |
| `lem:ports` | `resolution_leaves` | [Stability](../lean/OPR/Stability.lean) | The representative retains exactly the input taxa. |
| `lem:input` | `degree_four_count` | [Bounds](../lean/OPR/Bounds.lean) | Degree-four vertices correspond in number to variables. |
| `lem:input` | `input_certificate` | [Claims](../lean/OPR/Claims.lean) | The tree has distinct labels and linear size, with a polynomial matrix. |
| `lem:clause` | `baseCost_formula` | [Bounds](../lean/OPR/Bounds.lean) | The baseline at a site depends only on its clause size. |
| `lem:clause` | `comb_fitch` | [Reduction](../lean/OPR/Reduction.lean) | The continuation state records whether any literal is matched. |
| `lem:clause` | `tree_fitch_score` | [Reduction](../lean/OPR/Reduction.lean) | The left endpoint contributes the penalty of an unmet clause. |
| `lem:clause` | `exact_score` | [Claims](../lean/OPR/Claims.lean) | Site penalties add over the list of clauses. |
| `lem:clause` | `sparse_balanced_data` | [Claims](../lean/OPR/Claims.lean) | The sites are balanced and each literal costs two differences. |
| `thm:budget` | `completion_score_le` | [Budget](../lean/OPR/Budget.lean) | Replacing neutral modes by negative ones cannot raise the score. |
| `thm:budget` | `full_reduction` | [Claims](../lean/OPR/Claims.lean) | Each excess budget is feasible precisely at the corresponding Boolean threshold. |
| `thm:budget` | `satisfiable_iff_OPR` | [Main](../lean/OPR/Main.lean) | Attaining the baseline is equivalent to satisfiability. |
| `lem:double` | `cut_balance` | [Cut](../lean/OPR/Cut.lean) | Counting false literal incidences yields the cut identity. |
| `lem:double` | `edge_count` | [Cut](../lean/OPR/Cut.lean) | Each graph vertex contributes two edges to the total edge count. |
| `lem:double` | `edge_size` | [Cut](../lean/OPR/Cut.lean) | The clause of every edge uses exactly its endpoints. |
| `lem:double` | `cut_base` | [Cut](../lean/OPR/Cut.lean) | The signed graph has an explicit baseline. |
| `lem:double` | `cut_sparse` | [Cut](../lean/OPR/Cut.lean) | Every graph site is balanced at distance four from the mixed site. |
| `lem:distinct` | `distinct_characters` | [Distinct](../lean/OPR/Distinct.lean) | The character vectors distinguish all edges. |
| `lem:distinct` | `column_errors` | [Distinct](../lean/OPR/Distinct.lean) | Each cherry taxon differs from its reference state at exactly two sites. |
| `lem:distinct` | `distinct_taxa` | [Distinct](../lean/OPR/Distinct.lean) | The observed sequences distinguish all input taxa. |
| `thm:cut` | `cut_reduction` | [Cut](../lean/OPR/Cut.lean) | The cut threshold is equivalent to a precise refinement budget. |
| `lem:influence` | `passive_resolve` | [Radius](../lean/OPR/Radius.lean) | A mixed cherry removes local dependence on the mode. |
| `lem:influence` | `site_agree_active` | [Radius](../lean/OPR/Radius.lean) | The site score depends only on choices at active variables. |
| `lem:influence` | `active_distance_bound` | [Radius](../lean/OPR/Radius.lean) | Every active variable consumes at least two differences. |
| `lem:influence` | `local_influence` | [Claims](../lean/OPR/Claims.lean) | The distance bound and the influence restriction hold for arbitrary binary data. |
| `thm:unary` | `row_decomposition` | [Radius](../lean/OPR/Radius.lean) | The objective of compiled rows divides into a constant and unary buckets. |
| `thm:unary` | `optimizeRows_correct` | [Radius](../lean/OPR/Radius.lean) | Coordinatewise minimization optimizes all rows with listed owners. |
| `thm:unary` | `unary_decomposition` | [Claims](../lean/OPR/Claims.lean) | Unary sites have an exact separable score and decision rule. |
| `thm:unary` | `radius_three_algorithm` | [Claims](../lean/OPR/Claims.lean) | The coordinatewise algorithm is exact at radius three. |
| `lem:conditional` | `conditioned_score` | [Condition](../lean/OPR/Condition.lean) | With the prescribed modes fixed, the residual objective is a sum of unary terms. |
| `lem:conditional` | `conditioned_best` | [Condition](../lean/OPR/Condition.lean) | The conditioned optimizer minimizes over all free variables. |
| `thm:cover` | `search_le` | [Condition](../lean/OPR/Condition.lean) | Search returns the exact cached score and minimizes over overwrites on the list. |
| `thm:cover` | `cover_optimizer` | [Condition](../lean/OPR/Condition.lean) | Optimizing over the cover suffices for global optimality. |
| `thm:cover` | `cover_decision` | [Condition](../lean/OPR/Condition.lean) | The resulting test is exact for arbitrary refinements and ancestral assignments. |
| `lem:stability` | `score_lipschitz` | [Stability](../lean/OPR/Stability.lean) | Altering a leaf observation costs at most one additional change. |
| `lem:stability` | `one_site_bounds` | [Stability](../lean/OPR/Stability.lean) | Every site score lies within its Hamming distance of the reference score. |
| `lem:stability` | `aggregate_bounds` | [Stability](../lean/OPR/Stability.lean) | Summed Hamming distance bounds deviation from the reference total. |
| `lem:stability` | `aggregate_radius` | [Stability](../lean/OPR/Stability.lean) | A uniform radius controls the summed distance. |
| `lem:stability` | `ratio_bound` | [Stability](../lean/OPR/Stability.lean) | A small summed distance guarantees a multiplicative bound between any resolutions. |
| `thm:approx` | `total_tolerance` | [Condition](../lean/OPR/Condition.lean) | A uniform radius and a long enough comb imply the relative error criterion. |
| `thm:approx` | `all_cover` | [Condition](../lean/OPR/Condition.lean) | The entire vertex list always suffices as a cover. |
| `thm:approx` | `approximation` | [Condition](../lean/OPR/Condition.lean) | The selected tree meets a rational approximation ratio against every feasible witness. |
