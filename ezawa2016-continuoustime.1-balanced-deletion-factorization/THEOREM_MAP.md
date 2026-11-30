# Paper, definitions, and Lean correspondence

Every namespace below is `BalancedDeletion`. Paper sites `1,2,3` correspond to Lean/Python sites `0,1,2`. A set records only mutable survivors; immutable separating anchors are suppressed. Inactive entries `w(S,i)` with `i ∉ S` never enter a transition and are not included in the classification.

## Shared definitions

| Definition | Meaning |
|---|---|
| `State n`, `Rates n` | Finite survivor sets and real-valued deletion arrays |
| `unitRates` | Every active deletion rate is one |
| `outgoing`, `incoming` | Literal sums over outgoing and incoming deletion edges |
| `Nonnegative` | Active entries are nonnegative |
| `Balanced` | Outgoing sum is the survivor count; incoming sum is its deficit |
| `forward` | The actual finite-state forward generator, not an assumed product law |
| `IsForwardSolution` | Full-ancestor initial vector and `HasDerivAt` with the literal generator for every real time |
| `profile` | `c^(n−|S|)` |
| `noEvent`, `localFactor`, `iidLaw` | `exp(−nt)`, `exp(t)−1`, and their product profile |
| `Local` | A site's deletion rate is identical in all contexts where it survives; appropriate because its anchored local region is unchanged |
| `cycleRates` | The displayed three-site circulation family |
| `pairRates`, `pairLaw` | The actual restricted two-site process and its four endpoint functions |
| `historyMass` | Sum of products over ordered deletion histories, recursively choosing the last event |

All 18 definitions are copied byte-for-byte into Challenge. Challenge imports only Mathlib and contains no import from the proof library. Solution imports the substantive library. Every one of the 22 target signatures is generated directly from its library declaration and is identical in Challenge and Solution.

## Numbered statements and proof routes

| Paper result | Substantive declarations | Proof route |
|---|---|---|
| Theorem 2.1, balance and two probes | `balanced_iff_two_probes`, `balanced_forward_profile` | Literal sum over parent sets; the probes `1,2` solve the two scalar equations. The full state is handled separately. |
| Theorem 2.1, forward law and converse | `iid_derivative`, `iid_forward_of_balanced`, `balanced_of_iid_forward`, `iid_forward_iff_balanced` | Differentiate the stated exponential profile; necessity evaluates at `log 2`, `log 3` and cancels the nonzero global factor. |
| Theorem 2.1, uniqueness and endpoint law | `homogeneous_zero`, `forward_unique`, `endpoint_law_iff_balanced` | Induct on deletion deficit; integrate the scalar homogeneous difference using a zero derivative. Equality concerns the real-time forward solution exactly as stated in the paper. |
| Proposition 2.2, normalization and positivity | `iid_nonnegative`, `sum_profiles`, `iid_normalized` | Positive exponential and subset expansion of a product. Nonnegativity is asserted only for nonnegative time. |
| Proposition 2.2, exit change and source factors | `exit_increment`, `one_deletion_ratio`, `ezawa_factorization`, `factorization_from_isolated_histories` | Survivor-count change and the one-deletion probability divided by no-event probability. The anchor/unique-history interpretation is explained explicitly in the paper and RESEARCH. |
| Theorem 3.1, family and locality violation | `cycle_balanced`, `cycle_nonnegative`, `cycle_strictly_positive`, `cycle_not_local`, `factorable_nonlocal_family` | Exact eight-state enumeration and the remote-context rate difference. |
| Theorem 3.1, complete classification and minimality | `three_site_classification`, `three_site_nonnegative_classification`, `one_site_rigidity`, `two_site_rigidity`, `minimal_three_sites` | The twelve balance equations solve all active entries; small models are forced to unit rates. Minimality is restricted to the characterized balanced family. |
| Proposition 4.1 | `cycle_pair_restriction`, `pair_initial`, `pair_forward`, `pair_factorization_gap`, `pair_factorization_fails`, `forward_unique` | The restricted rates agree entry by entry; differentiate the four explicit coordinates; subtract their required product and prove strict positivity. |
| Lemma 5.1 | `history_mass_formula`, `cycle_two_deletion_weights` | Induction on number of events and incoming balance; direct two-order witness. |

The paper's 22 principal targets are listed in `lean/scripts/sync_interfaces.py` and `lean/palomar/BalancedDeletion/comparator.json`. Additional helper declarations supply the displayed proof steps.

## Interpretation and scope limits

The forward-solution predicate is not a probabilistic conclusion smuggled into a definition: it expands to a full initial vector and derivative equations for the explicit generator. The proof of the iff does not assume balance in the reverse direction. The fixed-ancestor restriction appears in the initial vector, and the paper's counterexample from a smaller ancestor uses a separately defined, explicitly matched generator.

The development does not construct a sample-path probability space. The standard finite-state CTMC/forward-equation correspondence is credited to Norris and supplies that interpretation for nonnegative rates. No new model-specific equality is left as a hypothesis. The informal description as adjacent-rank transportation polytopes is just the displayed balance equations. No all-size dimension theorem is claimed. Exact rank values in the checks are diagnostic computations only.

These are source-reviewed proof drafts. This map states intended and inspected correspondence, not an executed elaboration or kernel-check result.
