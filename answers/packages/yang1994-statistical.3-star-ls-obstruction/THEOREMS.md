# Paper–Lean correspondence

The paper and formal sources use ordinary **unweighted** least squares on unordered pairs. All declarations below are in `StarLS`. The generated Challenge repeats the definitions and exact target signatures; it imports only Mathlib. The Solution imports the substantive development. The pinned build compiled both modules and the substantive development.

| Paper statement | Lean declarations | Meaning and proof correspondence |
|---|---|---|
| Theorem 1, finite cone criterion | `zeroOptimal_iff`, `orthogonal_nuisance_iff`; helper `one_ray_improves` | Expands the squared norm. Nonpositive generator scores certify the entire nonnegative span; a positive score supplies the explicit improving ray. Orthogonal nuisance changes are included. |
| Lemma 2, actual labelled pair sum | `grouped_pairDot` | The leaf type `(Fin x ⊕ Fin y) ⊕ (Fin z ⊕ Fin w)` has exactly the four prescribed cells. The ordered-pair sum divided by two equals the grouped expression after removing the diagonal. No cardinality or tree-model bridge is assumed. |
| Lemma 2, pendant fitting and interaction | `residualA_rows`, `residualB_rows`, `split_gram_formula`, `labelled_split_gram`, `split_score_formula`, `labelled_split_score` | The explicit pendant formulas make each residual row zero. Substitution into the actual pair inner product proves the displayed rational Gram formula, both against the second residual and against the unresidualized candidate split. |
| Theorem 3, complete sign classifier | `crossing_positive_iff`, `crossing_zero_iff`, `crossing_negative_iff` | Positive, zero and negative regimes are equivalent to the stated polynomial comparisons, because the denominator is positive. |
| Theorem 3, sharp crossing-pair order | `crossing_nonpositive_small`, `eight_taxon_gram`, `crossing_family_formula`, `crossing_positive_all_orders` | Positive integer cells with total at most seven have nonpositive interaction; `(1,3,3,1)` gives `6/7`; `(1,3,m,1)` is positive for every integer `m ≥ 3`. This is not a minimum-taxon assertion for arbitrary wrong trees. |
| Section 4, concrete fully resolved trees | `split_systems_valid`, `trees_positive`, `true_tree_distances`, `wrong_tree_distances` | Explicit binary trees have all eight labels and positive edges. Their five nontrivial compatible splits are disjoint even after complementation. Structural tree-distance recursion gives the stated cut-metric arrays. The degree-two root is suppressed in the unrooted interpretation. |
| Lemma 4, exact squares | `star_decomposition`, `star_minimum`, `star_attainment`, `candidate_score`, `exact_improvement` | Expands all 28 pair terms and completes the square for every real pendant vector. The exact minimum and displayed candidate score are polynomial identities. |
| Theorem 5, uniform positive metric family | `wrong_tree_beats_all_stars`, `metric_tree_counterexample`, `improvement_lower_bound` | For `0 < ε ≤ 1/16`, the actual wrong binary metric has error at least `5/112` below every star, including stars with signed pendant parameters. |
| Theorem 5, exact condition and rational instance | `improvement_iff`, `rational_witness` | The displayed family improves exactly when `512 ε² − 4 ε − 3 < 0`; the three scores at `ε=1/100` are checked by rational arithmetic. |

## Scope of the correspondence

The finite-cone theorem is formalized for finite Euclidean coordinates. Its interpretation for an arbitrary supplied distance matrix uses the standard normal equations derived in the paper. The general matrix inverse and the prototype's runtime are not separate Lean claims. The crossing-profile calculation and the eight-taxon example do include their concrete labelled-pair and tree-distance bridges in the Lean source.

The two explicit split lists are checked for resolution and disjointness up to complementation. Their identification with the interior edges of the two displayed trees follows by inspecting the displayed tree constructors. The tree-distance identities are checked in Lean.

The paper also discusses the original question, earlier literature, and the unconstrained optimizer as context. These contextual claims are not advertised as separately formalized results. In particular the package does not establish the original likelihood/least-squares contrast, sampling calibration, or the negative-internal-coefficient conjecture of Sitnikova, Rzhetsky and Nei.

## Independent Palomar targets

The 19 target signatures are generated from the substantive declarations by `lean/scripts/sync_submission.py`. The Challenge has 19 deliberate proof placeholders; the substantive development and Solution have none. `lean/scripts/Audit.lean` and the audit of the Solution reported only `propext`, `Quot.sound`, and `Classical.choice`. The shipped Comparator accepted the 19 targets in both NanoDa and the default Lean kernel.

The archived statement of `star_decomposition` lacked parentheses around the last sum's summand. The checked statement sums the whole pendant deviation before squaring, as in Lemma 4 of the manuscript.
