# Scope of the Lean proofs

| Model component | Lean coverage |
| --- | --- |
| Common-rate generator | `generator_entries` proves the diagonal, off-diagonal and zero row-sum identities from the destination matrix. |
| Edge transitions | `kernel_eq_poisson` proves equality of the exponential kernel and the Poisson-weighted series. `kernel_stochastic` proves nonnegativity and unit row sums for nonnegative time and rate. `kernel_zero` gives the identity kernel at zero time. |
| Symmetric source model | `symmetric_kernel` computes the diagonal and off-diagonal entries using the constant averaging matrix. |
| Equality classes | `classify_equalities` identifies all five events. `cells_probability` proves nonnegativity and unit total mass for the grouped probabilities given stochastic branch kernels and a root law. |
| Special cases of grouped observations | `sister_cells_equal` proves equality of the cells in which either sister is the differing tip. `binary_distinct_cell_zero` proves that a binary alphabet gives no mass to all-distinct labels. |
