# Lean scope

Taxa are elements of `Fin n`. The Lean model represents each unordered
split by its side avoiding taxon zero. The Python model selects the
side whose bit mask is smaller. The pair projection has zero diagonal
and sums the table entries containing the pair off the diagonal.

- `one_split_projection` and `projected_decomposition` give the one-split count, the nonnegative pendant shift, and linearity.
- `invisible_crosses` proves that every size-`m` subset crosses an invisible split. `visibility_threshold` proves the exact threshold for all split coefficients to be positive.
- `boundary_kills_pendants` cancels the pendant shifts from an internal mixed boundary difference. `pendant_inverse` inverts the rank-one pendant system.
- `boundary_project_formula` gives the linear coefficient of each input subset. `sharp_boundary_norm` proves the exact weighted absolute-sum perturbation norm and gives an attaining input.

The manuscript uses Neighbor-Net consistency to obtain the order. It
proves isolation of a circular split at its two gaps, the canonical
fiber characterization and global identifiability, and the closed
binomial count for the perturbation norm. The recognition algorithm,
its complexity and the numerical fit are manuscript scope.

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
```
