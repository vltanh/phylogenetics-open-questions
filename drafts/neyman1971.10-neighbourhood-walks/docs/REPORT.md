# Manuscript-to-source audit

The comparison includes 19 uncompiled Lean targets. Five categories are encoded in Neyman's order with the candidate outgroup first. The directed walk uses the actual matrix exponential of the sparse substitution generator. Its rooted tree law sums over both ancestral states and yields an ordered triplet of leaf labels before the equality categories are formed.

| Paper location | Compared targets | Representation |
| --- | --- | --- |
| Theorem 1 | `cell_sum`, `odd_gap`, `all_cells`, `variance_gap`, `gap_vanishes_iff`, `strict_outgroup`, `truncation_bound` | Normalized equality probabilities, nonstationary root law, semigroup and conditional variance, and conditioning on Poisson cutoffs on all four tree edges |
| Theorem 2 | `spectral_equivalence`, `graph_parameters`, `graph_ambiguity` | Finite eigenspace expansions, a common numerical spectral table, and the two nonisomorphic graphs on 16 states |
| Product model and Theorem 3 | `coordinate_product`, `factor_at_zero`, `factor_positive`, `curve_cons`, `cancel_coordinate`, `first_zero`, `curve_identifies`, `hankel_rank`, `finite_observations` | Full independent coordinate-tip law with arbitrary initial joint root, complex factor zero, permutation of recovered coordinate factors, and finite exact positive-moment recovery |

Nine direct holes remain in `all_cells`, the private `markov_data` lemma used by `strict_outgroup`, `truncation_bound`, `spectral_equivalence`, `graph_ambiguity`, `coordinate_product`, `curve_identifies`, `hankel_rank`, and `finite_observations`. The variance decomposition and equality condition have draft proof scripts. The public strict-outgroup proof derives the inequality by comparing two distinct reachable rows, with the stochastic-semigroup properties isolated in the private lemma. All scripts await elaboration. The finite graph parameter target uses an unevaluated kernel-decision proof.

Exact rational checks compare the forward formula to direct enumeration for 18 asymmetric small examples and verify a five-atom double-Hankel moment system. The 16-state graphs have exactly the stated integer common-neighbour counts and distinct induced triangle counts. Their heat kernels are compared numerically, and a directed three-cycle and a mixed-alphabet product illustrate the formulas. The exact finite-atom argument is an identification result. The program does not estimate rates via numerical analytic continuation of noisy data. [Checks](../checks/verify.py)
