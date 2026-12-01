# Mixed multiplication gates under compression of bilinear maps

**Partial for `kruskal1977.3`.** An array with I independent first-input directions and a presentation using L mixed quadratic products admits an M-dimensional first-input restriction of tensor rank at most 2(L−I+M). Kruskal's proposed full saving of I−M gates holds for M=1 and whenever every M-dimensional restriction retains an output span of dimension at least L−I+M. The coefficient-one bound for arbitrary intermediate dimensions remains open.

The original p. 109 uses the second-mode slab dimension in the Fiduccia–Zalcstein residual term. The catalogue transcribes this subscript as 1. The requested replacement is the multiplicative length of the compressed map. An echelon matrix gives the coordinate basis of the chosen input subspace. [Original paper](https://doi.org/10.1016/0024-3795(77)90069-6).

[Paper PDF](docs/paper.pdf) · [LaTeX source](docs/paper.tex) · [Sources and provenance](docs/CREDITS.md)

The paper and Lean proofs start with a homogeneous quadratic presentation over a field, allowing both scalar factors in a gate to depend on both inputs. The transfer to minimal straight-line multiplicative length uses the published quadratic normal-form theorem for independent commuting inputs over the reals. The formal package starts after this transfer.

## Lean and Palomar

The local draft build passed for all six public solution declarations with Lean 4.36.0 and Mathlib v4.36.0. The axiom audit passed for 86 declarations. The intentional benchmark holes are confined to the challenge. External-kernel comparison is pending.

| Paper | Lean declarations |
| --- | --- |
| Theorem 1, elimination on a sheared subspace | `eliminate` |
| Theorem 2, separated residual circuit and uniform bound | `residual`, `half_bound` |
| Theorem 3, conditions ensuring the full saving | `independent_exact`, `one_row`, `saturated_bound` |

Run `lake build` and `lake env lean scripts/Audit.lean` from `lean/`. The benchmark contains the [challenge](lean/palomar/MixedCompression/Challenge.lean), [solution](lean/palomar/MixedCompression/Solution.lean), [comparison settings](lean/palomar/MixedCompression/comparator.json) and [registry metadata](lean/palomar/MixedCompression/formalization.yaml).
