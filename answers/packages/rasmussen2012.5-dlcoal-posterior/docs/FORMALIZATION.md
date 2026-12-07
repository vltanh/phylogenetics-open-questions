# Formalization scope

Theorem 1 supplies `bridge_order_statistic_density`, the ordered-time density identity in the transformed Yule clock. Its interpretation as a sampled bridge uses the manuscript's marked birth–death coefficient calculation, the conditional change of clock, and the labelling argument.

Theorem 2 supplies `branch_configuration_probability`, which identifies the finite configuration kernel with the sum of the weights of its legal merge paths for a supplied lineage-count kernel. `independent_module_normalization` distributes the module normalization over the product with positive completion factors. `projected_traceback_law` gives the normalized weight of a projected finite trace. The derivation of the population count kernel from exponential clocks and the combined stochastic dated-history and reconciliation traceback are manuscript results.

Theorem 3 takes a probability measure on a measurable space of histories and a measurable likelihood in `[0, 1]`. Lean constructs the normalized posterior, proves the independence step is measurable and preserves the posterior, and bounds its total-variation distance after repeated steps through a common posterior submeasure. `rejection_waiting_time` identifies the accepted law and geometric mean. `traceback_posterior_law` integrates the supplied measurable conditional traceback kernel with the posterior. Example 4 verifies the positive rare-count expression and the one-third acceptance lower bound for the three-copy topology.

The [synthetic executable checks](../checks/verify.py) cover the count coefficients, bridge sampling, labelling, finite configuration probabilities, and posterior arithmetic. The [direct nested genealogy oracle](../checks/independent.py) enumerates unrestricted pair merges with exact fractions and checks normalization after inner and outer daughter completion. General floating-point error control and integration into DLCoalRecon are open.

Verify the archive by unpacking it and running the Python checks from its root. Run the Lean commands from the extracted `lean` directory.

~~~sh
lake +leanprover/lean4:v4.37.0-rc1 build
lake +leanprover/lean4:v4.37.0-rc1 env lean scripts/Audit.lean
lake +leanprover/lean4:v4.37.0-rc1 comparator --config=palomar/DLCoalPosterior/comparator.json
~~~

The last command requires the Palomar Comparator and NanoDa on `PATH`. Comparator takes the theorem statements from `Challenge.lean` and the proofs from `Solution.lean`.
