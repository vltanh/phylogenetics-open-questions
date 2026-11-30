# Exact paper-to-Lean correspondence

**Lean status: source-reviewed, uncompiled**. The mathematical paper contains four theorems and one proposition, all proved by hand. The independent Lean Challenge/Solution contains 23 source-level targets, a deliberately narrower mathematical boundary than the entire paper.

| Paper result | Lean targets | Gap |
| --- | --- | --- |
| Theorem 1: joint likelihood, MAP and data processing | `joint_nonneg`, `evidence_nonneg`, `joint_factor`, `posterior_times_evidence`, `posterior_nonneg`, `posterior_normalized`, `full_joint_normalized`, `sum_min_le_min_sums`, `min_add_bound` | Finite multi-edge MAP optimality and the necessary-and-sufficient common-MAP equality condition are hand-proved; not formalized as one end-to-end theorem. |
| Theorem 2: calibration, credible sets | `posterior_fibre_calibration`, `credible_miss_bound` | Finite prior-predictive averaging and shortest-prefix exchange proof are hand-proved, not formalized. |
| Theorem 3: filtered sufficient statistic | `seed_three_outcomes_normalized`, `seed_three_outcomes_nonneg`, `seed_factorization`, `independent_double_count_counterexample` | Full d-position filtered multinomial factorization and count-data sufficiency are hand-proved and independently checked in Python, not in Lean. |
| Theorem 4: strict improvement | `witness_single_law0`, `witness_single_law1`, `witness_pair_overlap`, `witness_count_overlap`, `witness_distance_overlap`, `witness_strict_improvement` | Full pair-overlap enumeration is the Lean witness; counting and distance fibres are expressed by exact rational finite closed forms. |
| Proposition 5: identifiability boundaries | `selected_zero_ambiguity`, `identity_categories_distinguish` | General identity-dependent score-selection impossibility is exemplified rather than a fully formalized family theorem. |

Canonical definitions and complete proof-source texts are duplicated, with the original namespace changed, into an **independent** `Challenge.lean` (only posed statements have intentional `sorry`) and `Solution.lean` (complete proof text, no `sorry`). They import Mathlib directly, not the canonical result module. The synchronization script verifies both independent files against `SpacedBayes/Defs.lean` and `SpacedBayes/Main.lean`, and checks for admissions, unsafe or native decision escapes. This is textual source checking, **not Lean elaboration or kernel assurance**. Pinned toolchain `v4.37.0-rc1`, Mathlib SHA from the packaged manifest.

The proof map must not be read as a claim that the entire paper's theorem hypotheses and conclusions were mechanized in Lean. Properly closing that gap would require the actual categorical likelihood construction and multinomial sufficiency, generic finite MAP/credible optimization, and implementation refinement.
