# Lean verification

The Lean solution proves the covariance identity obtained by summing branch increments, strict monotonicity of effective Ornstein–Uhlenbeck depth, and recovery of rooted clades and positive edge lengths from Brownian covariance. It proves diagonal-contrast recovery under the kernel condition and its specialization to a nonnegative exposure column. The feasibility statements give exact equivalences for model membership and covariance collisions. The quartet construction certifies distinct rooted topologies, positive edge lengths and environmental variances, a common prescribed height, and equal tip covariance.

The Gaussian law, stochastic integrals, conditional means, positive definiteness, covariance likelihood, and linear-programming complexity are manuscript results. The exact rational checker tests recovery and collisions on synthetic inputs.

From `lean/`, run `lake build` and `lake env lean scripts/Audit.lean` using the pinned toolchain. The [Comparator configuration](lean/palomar/SharedSelection/comparator.json) specifies the audited declarations and external kernels. The [metadata](lean/palomar/SharedSelection/formalization.yaml) maps the declarations to the manuscript.
