# Mixed multiplication gates under compression of bilinear maps

**Partial for `kruskal1977.3`.** An array with I independent first-input directions and a presentation using L mixed quadratic products admits an M-dimensional first-input restriction of tensor rank at most 2(L−I)+M. Kruskal's proposed full saving of I−M gates holds for L=I, for M=1 and whenever every M-dimensional restriction retains an output span of dimension at least L−I+M. The coefficient-one bound for arbitrary intermediate dimensions remains open.

The original p. 109 uses the second-mode slab dimension in the Fiduccia–Zalcstein residual term. The requested replacement is the multiplicative length of the compressed map. An echelon matrix gives the coordinate basis of the chosen input subspace. [Original paper](https://doi.org/10.1016/0024-3795(77)90069-6).

[Paper PDF](docs/paper.pdf) · [LaTeX source](docs/paper.tex) · [Sources and provenance](docs/CREDITS.md)

The paper and Lean proofs start with a homogeneous quadratic presentation over a field, allowing both scalar factors in a gate to depend on both inputs. The transfer to minimal straight-line multiplicative length uses the published quadratic normal-form theorem for independent commuting inputs over the reals. The formal package starts after this transfer.

## Lean and Palomar

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The formal result concerns the displayed presentation over a field.

| Paper | Lean declarations |
| --- | --- |
| Theorem 1, elimination on a sheared subspace | `eliminate` |
| Theorem 2, separated residual circuit and uniform bound | `residual`, `half_bound` |
| Theorem 3, cancellation on the retained subspace | `dimension_bound` |
| Theorem 4, conditions ensuring the full saving | `independent_exact`, `one_row`, `saturated_bound` |

Run `lake build` and `lake env lean scripts/Audit.lean` from `lean/`. The benchmark contains the [challenge](lean/palomar/MixedCompression/Challenge.lean), [solution](lean/palomar/MixedCompression/Solution.lean), [comparison settings](lean/palomar/MixedCompression/comparator.json) and [registry metadata](lean/palomar/MixedCompression/formalization.yaml).
