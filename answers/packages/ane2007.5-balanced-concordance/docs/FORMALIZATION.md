# Draft Lean alignment

A map sends each labelled locus to a finite topology label. The positive count of a label is the occupancy of a cluster. The stratum is either the number of occupied labels paired with zero or the number paired with the largest size. Calibrated masses use the same original DP normalizing constant as the paper.

- `preserve_stratum` states the exact calibration in Equation (1).
- `degree_stochastic_order`, `two_gap_order` and `minor_gap_order` state the tail orders of Theorem 1. The first allows a shared likelihood in a fixed stratum. The final two compare prior predictive gaps.
- `coefficient_normalizer` states the formula with a cap on the largest size. The equality for an exact largest size follows by subtracting its preceding cap.
- `exact_conditional` states Theorem 2 using conditional normalization of the locus likelihood.
- `strict_pair_change` states the projectivity obstruction from the induced two-locus marginal.
- `dirichlet_ratio_transfer` states the probability-ratio inequality used to prove the orderings for the distinct-topology mixture.

Eight proof bodies remain unfinished. The manuscript includes the coefficient complexity, calibration derivative, product-weight impossibility, and the interpretation of the mixture. Lean compilation and Comparator execution were deferred. The standalone metadata uses Palomar v0.4 schema revision 99c678e569c7c4c0772db297c5ddd5e4c9b6322e, SHA-256 25ff6b25ca4511635aff4443cf20480c15e59dddf19591c730950b442ea54fce.
