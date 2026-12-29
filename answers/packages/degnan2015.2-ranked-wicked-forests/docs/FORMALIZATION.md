# Correspondence between the paper and Lean

The [manuscript](paper.tex) and [formalization manifest](../lean/palomar/RankedForests/formalization.yaml) use the same labels. Each row maps a numbered argument to its source declarations. The [target map](../checks/target-map.json) connects them to the `RankedForestsChallenge` statements in [Challenge](../lean/palomar/RankedForests/Challenge.lean) and [Solution](../lean/palomar/RankedForests/Solution.lean). The declaration audit checks the proofs and their dependencies.

| Paper argument | Source | Declarations |
| --- | --- | --- |
| Evaluation of finite expressions (`lem:polys`) | [Polynomial](../lean/RankedForests/Polynomial.lean) | `peval_group`, `samePoly_sound` |
| Evaluation of finite expressions (`lem:polys`) | [Main](../lean/RankedForests/Main.lean) | `peval_append`, `peval_scale`, `peval_difference` |
| Small-tree dominance (`lem:small`) | [Main](../lean/RankedForests/Main.lean) | `small_certificates`, `certificate_nonneg`, `small_dominance` |
| Likelihoods of the two rankings (`prop:formulas`) | [Main](../lean/RankedForests/Main.lean) | `five_polynomials` |
| Reciprocal interval region (`thm:region`) | [Main](../lean/RankedForests/Main.lean) | `pair_region` |
| A rational witness (`prop:witness`) | [Main](../lean/RankedForests/Main.lean) | `witness_parameters`, `witness_values`, `five_wicked` |
| Minimum taxon count (`thm:min`) | [Main](../lean/RankedForests/Main.lean) | `minimum_taxa` |
| Simultaneous relabeling (`lem:transport`) | [Permutation](../lean/RankedForests/Permutation.lean) | `exchange_below`, `masks_bounded`, `swap_rankings`, `lineage_permutation` |
| Simultaneous relabeling (`lem:transport`) | [Renaming](../lean/RankedForests/Renaming.lean) | `exchange_state`, `exchange_allowed`, `exchange_rate`, `exchange_transfer`, `exchange_polynomial` |
| Simultaneous relabeling (`lem:transport`) | [Transport](../lean/RankedForests/Transport.lean) | `swap_injective`, `relabel_mem`, `relabel_injective`, `relabel_polynomial`, `relabel_wicked`, `normalize_rank` |
| Excluding other partners (`lem:screen`) | [Coverage](../lean/RankedForests/Coverage.lean) | `canonical_pair`, `canonical_iff`, `partner_unique` |
| All minimum forests (`thm:classification`) | [Classification](../lean/RankedForests/Classification.lean) | `five_pair_criterion`, `unique_partner`, `forest_bound`, `forest_attains` |
| Threshold and boundary identity (`prop:boundary`) | [Main](../lean/RankedForests/Main.lean) | `collapsed_margin` |
| Threshold and boundary identity (`prop:boundary`) | [Intervals](../lean/RankedForests/Intervals.lean) | `linear_margin`, `slope_bounds`, `earliest_interval`, `boundary_loss` |
| Projection onto the final interval (`thm:projection`) | [Intervals](../lean/RankedForests/Intervals.lean) | `terminal_necessary`, `terminal_sufficient`, `terminal_projection` |

## Interpretation

[Defs](../lean/RankedForests/Defs.lean) enumerates ordered pair mergers on the current partition. The recorded union clades use leaf bits 1, 2, 4, 8, 16 on five taxa. The order runs from youngest to oldest. In `rankedPolynomial` a state is a prefix length of the gene ranking. Its waiting rate counts all pairs in a common population, while `allowed` tests the next prescribed pair. The recurrence ends with `rootWeight`. Each real parameter is the survival over a consecutive speciation interval. Unused entries of the infinite sequence may take arbitrary values in the same open unit interval.

[Polynomial](../lean/RankedForests/Polynomial.lean) proves evaluation identities for sparse rational lists, including grouping by ordered variable keys. [Main](../lean/RankedForests/Main.lean) checks and evaluates the lower-bound certificates, the matching and cross likelihoods, and the positive interval witness. Its `minimum_taxa` uses existence of a reciprocal pair, which is equivalent to existence of a forest with at least two members.

The five-taxon label action is a word of adjacent exchanges. [Transport](../lean/RankedForests/Transport.lean) carries both rankings along one word. [Sign](../lean/RankedForests/Sign.lean) certifies each discarded comparison by a nonnegative expansion in survival factors and their complements. [Coverage](../lean/RankedForests/Coverage.lean) checks that each distinct rival of a representative either forms the designated pair or has such a certificate in at least one direction. [Classification](../lean/RankedForests/Classification.lean) removes the representative restriction and proves both the bound on forest size and its attainment.

[Intervals](../lean/RankedForests/Intervals.lean) gives the lower threshold for the first survival parameter and proves both directions of the terminal condition. The collapsed point has zero first and second durations. The construction takes strictly positive durations by lowering both survival parameters by one quarter of the positive boundary margin.

The [model discussion](REPORT.md) specifies the mathematical interpretation. The [independent checks](../checks/VERIFICATION.md) use exact arithmetic for the finite classification and a numerical Markov chain for the witness.
