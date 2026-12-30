# Formal scope

Lean proves empirical and moment identities, an iid vector central limit theorem given matching Gaussian projections, weak-limit transformations including the drifting minimum, coalescent density comparisons, likelihood second-moment and testing bounds, and the finite-sample largest-frequency bound for independent labels. Density integration, construction of the Gaussian laws, triangular-array limits, stochastic remainders, recurrence, conditional bootstrap arguments, product likelihood identification and restriction to triples use the manuscript proofs.

The [formalization metadata](../lean/palomar/CoalescentPCA/formalization.yaml) maps the Challenge declarations to their paper arguments. The proof library uses the `CoalescentPCA` namespace. The Solution replays the library in `CoalescentPCAChallenge`.

| Argument | Hypotheses and conclusions |
|---|---|
| Projection | `pairCoordinate` gives the signed coordinate. `empirical_centering_identity` removes the anchor exactly. |
| Limits | `iid_vector_clt` applies scalar convergence to each linear functional. `score_two_atom_limit` takes a majority probability limit and a two-state approximation. `bootstrap_probability_limit` takes the CDF approximation. |
| Star | `local_star_scores` subtracts the population centers. `local_star_limit` maps a joint weak limit of the displacement and fluctuations. `local_star_order` gives strict change when ray zero wins. |
| Testing | `concordant_density_ratio` and `discordant_density_ratio` compare the explicit densities. `bounded_likelihood_second` and `local_second_moment` control an integral and its power. `testing_floor` takes the bound for the sample likelihood ratio and an event of probability at most one under the alternative. |
| Confidence | `label_confidence` derives the largest-frequency inequality directly for independent label observations using Mathlib's Hoeffding inequalities. `score_frequency_identity` transfers the label parameter to the population residual and recentred score. |

The manuscript derives the distribution-estimation obstruction by reducing estimation to testing. It gives the nominal radius, native score set and family coverage across triples. The executable implements the interval and candidate label rules.
