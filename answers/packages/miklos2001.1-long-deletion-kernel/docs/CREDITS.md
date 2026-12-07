# Credits and Lean correspondence

István Miklós and Zoltán Toroczkai posed the extension to long deletions. István Miklós, Gerton Lunter and Ian Holmes developed the long-indel trajectory and chop-zone likelihood. Kiyoshi Ezawa gave factorization criteria and local probability equations. Brian Munsky and Mustafa Khammash developed finite state projection. Heejung Shim and Bret Larget gave the BayesCAT complete-history likelihood. [Source paper](https://doi.org/10.1007/3-540-44696-6_1) · [Long-indel model](https://doi.org/10.1093/molbev/msh043) · [Factorization](https://doi.org/10.1186/s12859-016-1105-7) · [Local equations](https://doi.org/10.1186/s12859-016-1167-6) · [Finite state projection](https://doi.org/10.1063/1.2145882) · [BayesCAT](https://doi.org/10.1111/biom.12640)

The-Anh Vu-Le directed the catalogue work.

| Manuscript result | Lean declaration in `LongDeletionChallenge` |
| --- | --- |
| Geometric birth rate normalization | `geometric_birth_sum` |
| Terminal aggregation of the deletion tail | `terminal_deletion_sum` |
| Retained event rate budget | `jump_row_le` |
| Substochastic step in Equation 5 | `uniform_step_substochastic` |
| Unit-interval entries of the finite Poisson kernel | `finite_kernel_entry_bounds` |
| Entrywise Poisson remainder in Equation 5 | `uniformizationTail` |
| Geometric drift estimate in Theorem 2 | `geometric_drift_nonpos` |
| Decay of the scalar bound in Theorem 2 | `exit_bound_tends_to_zero` |

The manuscript supplies the countable-state process, stopped expectation and nonexplosion, pathwise homology factorization, and the full homology and raw likelihood error bounds. The Lean statements use the finite Poisson-series kernel.
