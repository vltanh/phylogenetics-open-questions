# Formalization and verification

The package has 23 compared statements. Its independent Challenge includes the observation and parameter definitions. The implementation and Solution use exactly the same statement signatures. Source checks and the manuscript review are recorded separately from Lean verification. The entire Lean project is **uncompiled**.

| Paper location | Compared targets | Correspondence |
| --- | --- | --- |
| Model 1 equations | `match_cells`, `normalization`, `model_law` | Labelled outgroup, five equality probabilities, normalization and nonnegativity including binary states |
| Theorem 1 | `recover_fidelity`, `response_actual`, `slope_endpoints`, `response_decreases`, `image_iff`, `population_identifies` | Both derivative endpoints, monotonicity on the full search interval, image equivalence and identification of integer state count, outgroup and both clock fidelities |
| Boundary paragraph | `infinite_limit`, `star_symmetry`, `zero_time_law`, `zero_rate_law` | Limiting reciprocal zero, outgroup symmetry, coincident sisters and degenerate rate |
| Theorem 2 | `coverage`, `parameter_coverage`, `kl_contraction`, `stable_inverse` | First crossing up to arbitrary finite horizons, model specialization, sample-wise KL bound, and continuity with eventual discrete recovery at each interior true law. Taking the increasing union of crossing events gives all-time coverage. Combining the KL bound with the empirical strong law gives the convergence premise in the inverse. |
| Theorem 3 | `alphabet_projection`, `pooled_upper`, `pooled_excludes` | State-count interval decomposition and outgroup rejection by the unrestricted pooled maximum. The companion Python program generates the algorithm’s real-elimination query. |
| Theorem 4 | `conditional_split`, `exact_tail_level`, `wrong_split_consistency` | Unconditional product identity for the pool and fair binomial law, exact conditional size, and power against unequal discordant masses |

Nine direct proof holes remain in `image_iff`, `coverage`, `kl_contraction`, `stable_inverse`, `alphabet_projection`, `pooled_upper`, `conditional_split`, `exact_tail_level`, and `wrong_split_consistency`. The other implementations have draft proof terms. In particular, the derivative proof uses the mean value theorem and signs of the two endpoint slopes. The injectivity proof derives the outgroup from the strict pair ordering before applying monotonicity to the unknown reciprocal state count. All declarations still require elaboration and kernel verification.

The reference tests use exact rational arithmetic for conditional size, sequential first-crossing mass, candidate membership, saturated outgroup rejection and the original Markov kernels. Population inversion uses floating-point bisection with a numerical round-trip check. No external quantifier-elimination engine was run. [Executable tests](../checks/verify.py)
