# Lean alignment

A map assigns each labelled locus a topology. A topology's occupancy is its inverse-image cardinality. The stratum key records the number of occupied topologies and optionally the maximum occupancy.

- `preserve_stratum` proves the calibration in Equation (1).
- `stratum_event_order` and `degree_stochastic_order` give the conditional tail ordering of Theorem 1 with a shared nonnegative likelihood and positive stratum evidence.
- `two_gap_geometry`, `minor_gap_geometry`, `two_gap_order` and `minor_gap_order` prove the size identities and gap comparisons. The minor-gap comparison combines the orders at fixed maximum using the preserved stratum masses.
- `exact_conditional` proves Theorem 2 for normalized likelihood weights.
- `dirichlet_ratio_transfer` proves the balancing transfer inequality for the distinct-topology mixture.

The manuscript supplies the multinomial coefficient formula, strict change in two-locus agreement, tuning and projectivity arguments, and the full mixture law. Exact enumeration compares calibration and collapsed weights against labelled assignments.
