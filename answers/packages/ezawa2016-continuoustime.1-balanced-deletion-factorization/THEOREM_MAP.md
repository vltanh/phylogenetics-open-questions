# Paper and Lean correspondence

All declarations are in `BalancedDeletion`. Mutable sites use zero-based indices in the implementation.

## Numbered statements and proof routes

| Paper result | Substantive declarations | Proof route |
|---|---|---|
| Theorem 2.1, balance and two probes | `balanced_iff_two_probes`, `balanced_forward_profile` | Literal sum over parent sets. The probes `1,2` solve the two scalar equations. The full state is handled separately. |
| Theorem 2.1, forward law and converse | `iid_derivative`, `iid_forward_of_balanced`, `balanced_of_iid_forward`, `iid_forward_iff_balanced` | Differentiate the stated exponential profile. Necessity evaluates at `log 2`, `log 3` and cancels the nonzero global factor. |
| Theorem 2.1, uniqueness and endpoint law | `homogeneous_zero`, `forward_unique`, `endpoint_law_iff_balanced` | Induct on deletion deficit. Integrate the scalar homogeneous difference using a zero derivative. Equality concerns the real-time forward solution exactly as stated in the paper. |
| Proposition 2.2, normalization and positivity | `iid_nonnegative`, `sum_profiles`, `iid_normalized` | Positive exponential and subset expansion of a product. Nonnegativity is asserted only for nonnegative time. |
| Proposition 2.2, exit change and source factors | `exit_increment`, `one_deletion_ratio`, `ezawa_factorization`, `factorization_from_isolated_histories` | Survivor-count change and the one-deletion probability divided by no-event probability. The anchor/unique-history interpretation is explained explicitly in the paper and RESEARCH. |
| Theorem 3.1, family and locality violation | `cycle_balanced`, `cycle_nonnegative`, `cycle_strictly_positive`, `cycle_not_local`, `factorable_nonlocal_family` | Exact eight-state enumeration and the remote-context rate difference. |
| Theorem 3.1, complete classification and minimality | `three_site_classification`, `three_site_nonnegative_classification`, `one_site_rigidity`, `two_site_rigidity`, `minimal_three_sites` | The twelve balance equations solve all active entries. Small models are forced to unit rates. Minimality is restricted to the characterized balanced family. |
| Proposition 4.1 | `cycle_pair_restriction`, `pair_initial`, `pair_forward`, `pair_factorization_gap`, `pair_factorization_fails`, `forward_unique` | The restricted rates agree entry by entry. Differentiate the four explicit coordinates. Subtract their required product and prove strict positivity. |
| Lemma 5.1 | `history_mass_formula`, `cycle_two_deletion_weights` | Induction on number of events and incoming balance. Direct two-order witness. |
| Theorem 6.1, rates | `layout_code`, `cut_unit`, `cut_positive`, `cut_nonlocal`, `layout_increment` | Decode length by the alternative deletion sizes. The sign changes between regions. |
| Theorem 6.1, forward solution | `order_cancellation`, `layout_forward`, `layout_unique`, `layout_normalized`, `layout_nonneg` | Check the generator at the current remote state. Uniqueness proceeds by the number of inactive regions. |
| Theorem 6.1, isolated histories | `layout_diagonal`, `layout_factorization`, `uniform_counterexample`, `alignment_product`, `double_deletion` | The diagonal is the no-event probability. The requested runs are decoded by `destination` and unsupported lengths have zero probability. |
| Theorem 6.1, gap positions | `mask_product`, `inert_layout` | Distinct start and end positions allow at most one positive run on each side. Unsupported positions have zero probability. |

Lean checks the layout encoding, rate dependence, exit increments, forward equations and uniqueness for every initial layout, positivity of allowed rates, normalization and the isolated-history product for sets of deletion runs, including impossible positions and inert lengths. It also proves the single-site balance criterion and the smaller-ancestor failure formula. The paper interprets the finite states as sequences and uses the finite Markov chain correspondence.
