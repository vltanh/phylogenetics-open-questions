# Paper–Lean theorem map

The library uses `Sunflower` in `lean/Sunflower/Main.lean`. Challenge and Solution use `SunflowerChallenge`. The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

| Paper statement | Lean declarations | Exact interpretation and assumptions |
| --- | --- | --- |
| Proposition 1, forward projection deduction | `merge_singles` | Finite colors and edge supports; equal empty observations; pairwise disjoint supports; the explicitly stated binary merge rule; equal singleton observations. Conclusion: equal whole-group observation. |
| Proposition 1, converse | `overlap_prevents_uniqueness` | Equality restricts from a group to each singleton. Every overlap with the complementary union supplies a distinct rival preserving both entire groups. Singleton uniqueness then forces pairwise disjoint supports. The multicolor conclusion is not assumed. |
| Lemma 2, cardinality and factorization | `block_card`, `block_closed` | The concrete recursive finite type `BlockHistory e m b` has cardinality `blockWays e m b`, equal to `e.descFactorial b * a m b`. No graph theorem or counting formula is a hypothesis. |
| Lemma 2, coefficient support | `a_above` | `a m b = 0` when `m < b`. |
| Theorem 3, successful count | `good_card`, `count_formula` | The recursive sum/product type `GoodHistory e ms` has cardinality `goodWays e ms`, and this equals the explicit occupancy sum `closedCount e ms`. |
| Theorem 3, factorial product and finite regrouping | `falling_join`, `used_le`, `count_by_coefficients` | Natural falling factorials compose, each occupancy sum is bounded by `ms.sum`, and regrouping by that sum yields the coefficient formula. |
| Theorem 3, truncated range | `excessive_occupancy_zero` | Every occupancy term above `e` is zero. The displayed truncation is omission of those zero terms. |
| Theorem 3, denominator and ratio | `full_card`, `total_positive`, `probability_formula` | `FullHistory e n` is a dependent product of finite edge-choice sets. Its cardinality is the positive product when `e>0`. `successProbability` is explicitly the ratio of the two concrete counts; the displayed formula substitutes the proved numerator. |
| Proposition 4, coefficient update | `coefficient_convolution` | Equality of finite sums, including the zero contribution when the first occupancy exceeds the requested degree. Initial coefficients follow directly from the definitions. |
| Corollary 5, zero and singleton petals | `zero_color`, `remove_zero_colors`, `one_color_step`, `singleton_petals` | Empty petals can be removed; singleton steps multiply by the remaining number of slots. |
| Corollary 5, sharp capacity | `positive_weight_uses_slots`, `too_many_colors`, `a_one_positive`, `good_positive`, `capacity_iff` | Under exactly `∀m∈ms, 0<m`, positivity is equivalent to `ms.length ≤ e`. Empty petals are removed first for the cover interpretation. |
| Proposition 6, monotonicity | `observation_monotonicity` | If every equality of larger observations implies equality of smaller observations, uniqueness for the smaller family implies uniqueness for the larger. |

## Concrete definitions

`BlockHistory` records, at each insertion, either a reused edge within the current color's occupied bins or a newly used bin, with explicit finite ranges. `GoodHistory` processes the private groups sequentially and reindexes the remaining bins. It retains earlier birth ranks, so it does not identify different choices from previous groups. `FullHistory` records a rank in the entire edge set at every step.

The associated numerical recurrences are separately defined, and `block_card`/`good_card` prove their cardinalities. The development does not define `GoodHistory` to have the desired closed-form size, and the count formula is not assumed in a hypothesis.

## Paper-level application and excluded claims

The bijection between the recursive rank records and actual graph insertion histories is constructed in Section 3 of the paper, but is not formalized. The published uniform leaf-insertion result and two-set amalgamation criterion are cited background. Their multicolor logical deduction is formalized generically by Proposition 1; no Lean type of phylogenetic trees is introduced. Transitivity of graph restriction instantiates Proposition 6 for the subcover bound at paper level.

The operation count and the Python code are not formally verified. In particular, there is no claim that Lean extracts the supplied calculator. The mathematical count applies to every size; finite computation independently checks its graph interpretation at small sizes.

The research ledger lists collision-moment extensions that were considered and deferred. They are not numbered results of the submitted paper, not Palomar targets, and not advertised as formally proved.

This package therefore offers exact paper/formal agreement on the explicitly stated finite model and projection deductions, with a transparent external boundary for the phylogenetic application. It does not offer an end-to-end kernel-checked theorem about graph-valued random trees.
