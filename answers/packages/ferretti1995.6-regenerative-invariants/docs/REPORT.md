# Draft statement audit

| Paper claim | Lean declaration | Draft state |
| --- | --- | --- |
| Lemma 1, tour length and state occupation expectations | cycle_moments | Proof unfinished |
| Lemma 1, independent return cycles after the first hit | regenerative_law | Proof unfinished |
| Theorem 1, group means and finite second moments | group_expectations | Proof unfinished |
| Theorems 1 and 2, exact mean, almost-sure ratio and regular studentized limit | inference | Proof unfinished |
| Theorem 2, inclusion of fixed-horizon rejection events | fixed_horizon | Proof body drafted |
| Section 4, two-state example arithmetic | example_moments | Proof body drafted |

The draft uses all finite pattern types with decidable equality, finite-distribution formulae for path events, and countable sums for tour moments. Tour words store the right endpoint instead of the left. Both endpoints are the anchor, so this preserves each occupation count and length. The model assumes the finite-state initial law and transition probabilities. Irreducibility requires a positive path of at least one step between every pair, including a positive return from each state. For a finite irreducible stochastic chain this holds.

The paper homogenizes a polynomial on the simplex before evaluation. The draft represents the resulting form using a coefficient on each word of the specified degree. The Python implementation also permits shorter terms by padding with return lengths. The paper’s complexity bound and the argument about failure under general stationary dependence remain textual. The sample-horizon claim is expressed as a rejection-event inclusion. The numerical two-state example is stated after applying the closed-form cycle moment identities.

The reference checks compare 1,080 rational moment identities on finite two-state chains and test the worked example’s occupation variance, plug-in bias, factor ordering and partial cycles. A separate reading compared the manuscript with the Lean signatures. No Lean compilation, Comparator execution or Palomar preflight was performed.
