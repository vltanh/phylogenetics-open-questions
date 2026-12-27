# Draft Lean scope

| Draft declaration | Manuscript claim |
| --- | --- |
| `committed_values_are_reference` | Theorem 1, every committed value and delivered slot is correct |
| `fair_epoch_completion` | Theorem 1, completion under fair delivery and execution |
| `duplicate_slot_idempotent` | Section 2, repeated slot delivery |
| `cut_traffic_conservation` | Theorem 2, sum of incident rank bytes counts each crossing twice |
| `owner_incidence_bound` | Theorem 2, per-rank deterministic weight bound |
| `numeric_portfolio_associative` | Section 2, reduction of score/name pairs |
| `private_comb_distinguishes_order` | Proposition 3, distinct private combs |
| `transcript_capacity` | Proposition 3, transcript alphabet counting |

The local state is scoped to one guide epoch with the original DAG
given. It records committed values and ordered slot values. It
models owner fairness through eventual result delivery and committed
execution of ready records. The discovery and late subscription
argument, Bernstein bound, storage and guide broadcast bounds and
the SCM attachment interpretation are in the manuscript.
The transcript count uses fixed-length bit strings. The manuscript
allows a variable-length transcript and gives the corresponding
asymptotic bound. All eight target proofs have explicit holes.
Lean compilation and Comparator were deferred.
