# Reading the census proof

The [article](docs/paper.pdf) uses counts of the states at a fixed generation. The [Challenge](lean/palomar/CriticalCensus/Challenge.lean) defines these laws through the parent list and the channel. The [Solution](lean/palomar/CriticalCensus/Solution.lean) connects the target statements to the library. Module names below are relative to `lean/CriticalCensus`.

| Article | Declaration and module | Content |
| :--- | :--- | :--- |
| Equation (1), Lemma 1 | `half_l1` in TVDistance, `census_antitone` in Monotonicity and `census_solvable_iff` in Criterion | Test distance, half the sum of absolute mass differences, and the positive-limit formulation. |
| Main theorem | `census_nonreconstruction` in Criterion | For an irreducible finite channel with every eigenvalue other than one in the specified disk, no fixed pair has positive limiting distance. |
| Lemmas 2 to 4 | `stride_control` in Stride, `stationary_exists` in Stationary and `positive_power` in Primitive | Power estimates from the characteristic polynomial, a positive stationary vector and a strictly positive power. |
| Equations (2) to (4), Lemmas 5 and 6 | `block_mean` in Drift, `energy_identity` and `control_energy` in Energy, `block_covariance` in BlockCovariance and `visible` in Visibility | Means, stationary average of the conditional variances, and control of the final signal by the accumulated noise. |
| Lemmas 8 to 10 | `common_lattice` in Lattice, `centered_defects` in Centering, `independent_limit` in LocalLimit and `local_comparison` in Application | Exact recovery, concentration and a weighted Gaussian estimate from Fourier inversion for finite independent blocks. |
| Lemma 11, Proposition 12 | `gaussian_rules` in Smoothing and `census_gaussian` in Replacement | Composition and quadratic remainder for Gaussian transitions, followed by replacement at successive cuts. |
| Theorem A, equation (9) | `irreducible_census` and `irreducible_profile` in Application | Upper bound, a single fixed pair with matching critical lower bound, and the normal distribution formula with uniform additive error. |
| Lemmas 13 and 14 | `closed_class_exists` in ClosedClass and `strict_separation` in Separation | Construction of the class and separation from a growing eigenmode. |
| Equation (10), Lemmas 15 to 17 | `survival_step` in Survival, `census_reduction` in Transfer, `extinction_criterion` in Extinction and `transient_threshold` in Transient | Exact survival recursion, reduction to extinction and its equivalence to the spectral bound. |
| Theorem B, Example 18 | `census_classification` in Classification and `erasure_threshold` in Erasure | Necessary and sufficient conditions for all starts, and the binary absorbing channel at spectral equality. |

The [formal audit](docs/REPORT.md) gives the scope of the proofs and the distinction between the mathematical formulation and its finite indexing.
