# Verification record

## What was checked

`checks/verify.py` completed 38,395 assertions using exact rational arithmetic. Seven tiny supplied-tree instances, with two to four leaves, state counts 2, 3, and 4, and grid parameters 2 or 3, were checked against independent literal ancestral-state sums. The test suite checks retained witnesses, full-grid coordinatewise coverage, positivity and sum bounds, bucket brackets, integer scoring with counts as large as `10^700+123`, root selection, branch rounding, and the stated error budget. A fractional JSON multiplicity is rejected. These finite checks exercise the invariant; they are not a proof for arbitrary instances.

`checks/audit_sources.py` verifies that:

- Challenge and Solution import only Mathlib independently.
- All shared definitions and all 15 target statement headers exactly match the library-generated text.
- Solution's full proof body is the ordered concatenation of the library bodies.
- The library and Solution contain no admission tokens, custom axiom declarations, `unsafe`, or `native_decide`.
- Exactly 15 intentional Challenge holes remain.

The metadata was checked against the formalization.yaml v0.4 JSON schema. LaTeX was built to a six-page PDF, references resolved, and the PDF visually reviewed. The bundle has a per-file SHA-256 manifest and an archive checksum; `checks/package.py --check` checks archive contents byte for byte.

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

The first five modules are independently concatenated into `PatternFPTAS.Solution` under namespace `PatternFPTASChallenge`. The Comparator exposes 15 principal statements; helper results remain in the Solution. The generator preserves the target statements exactly rather than restating them manually.

## What has not been checked

Lean compilation and kernel verification, an executed `#print axioms` audit, Comparator, and NanoDa have not run. The supplied `Audit.lean` and configuration are prepared for those future steps. The expected permitted standard axiom set is `propext`, `Classical.choice`, and `Quot.sound`; no dependency closure was machine-inspected. No Palomar submission or acceptance is claimed. No human peer review or exhaustive novelty certification has occurred.
