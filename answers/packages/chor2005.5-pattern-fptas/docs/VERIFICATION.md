# Verification record

## What was checked

The exact checker compares literal ancestral-state sums, exhaustive small-grid assignments, retained witnesses and integer scores.

The source audit compares the shared definitions and theorem headers with the generated modules. Only the Challenge contains statement placeholders.

## Formal boundary

The paper's probabilistic model is exactly the model defined in `Defs.lean`: uniform root, symmetric stochastic kernel, actual ancestral-state-summing pruning, shared edge parameters, fully observed finite-state patterns, and natural-number counts. Tree tables select actual parameter assignments; coverage is proved by induction, not assumed. `fptas_guarantee` states feasibility, positive site probabilities, and comparison with every admissible positive assignment for every integer `H >= 2` satisfying the stated precision inequality. The paper's ceiling supplies that inequality.

The formal theorem allows zero multiplicities as well; the paper discards zero counts before describing its positive-count input format. This does not change the objective. The theorem is on rooted full binary trees; the discussion of rerooting an unrooted representation is background. The closed parameter cube includes noise 1, representing the infinite-length endpoint. The theorem is for total NLL, not NLL after subtracting a topology-independent root term.

The paper's compactness explanation of optimum attainment and conventional rational bit-cost analysis are not formalized as topological or machine-cost theorems. The Python program is a separate exact implementation, not extracted Lean code. The mathematical bounds and recurrence agree at source level; no executable correspondence theorem is asserted.

## Correspondence

| Paper statement | Lean declarations |
| --- | --- |
| Lemma 2, grid domination | `grid_kernel_domination`, `rounded_pruning_domination` |
| Lemma 3, ranges | `prune_bounds`, `grid_prune_lower`, `site_upper`, `grid_site_range`, `bin_depth_sufficient` |
| Lemma 4, buckets and trimming | `bucket_bracket`, `trim_card_bound`, `same_key_domination` |
| Theorem 5, actual table and coverage | `table_feasible`, `table_nonempty`, `table_card_bound`, `table_coverage`, `continuous_coverage` |
| Lemma 6, integer score | `weighted_bin_score`, `winner_loss_bound` |
| Theorem 1, accumulated and relative guarantee | `additive_guarantee`, `baseline_loss`, `fptas_guarantee` |

The generator concatenates the proof modules in namespace `PatternFPTASChallenge`.

## Lean verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.
