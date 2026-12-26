# Rankings and sharp bounds for Pauplin and unrooted Fair Proportion

Partial result for [moulton2024.6](../../../questions/moulton2024.6.json).

The result settles extremal comparison and universal coincidence for Pauplin and unrooted Fair Proportion, including multifurcations. Other diversity indices, constrained lengths and general split systems are outside the comparison.

For every unrooted phylogenetic tree with `n ≥ 3` taxa, arbitrary internal degrees, nonnegative edge lengths and total length `L > 0`, the following bounds are sharp.

| Quantity | Exact maximum (supremum for strictly positive lengths) |
|---|---|
| Pauplin / unrooted Fair Proportion | `(n−1)/2` |
| Unrooted Fair Proportion / Pauplin | `2^(n−2)/(n−1)` |
| `(Pauplin − Fair Proportion)/L` | `(n−3)/(4(n−1))` |
| `(Fair Proportion − Pauplin)/L` | `0` at `n=3`, `1/24` at `n=4`, `1/16` at `n=5`, `11/160` at `n≥6` |

Explicit trees realize every extremum. A positive-weight concentration construction proves the same suprema when every edge length is strictly positive. The reverse additive extremum requires at most four leaf-to-edge path vertices, regardless of the total number of taxa.

## Rankings

Two leaves with the same neighbour rank by pendant length for both indices. For any ordered pair with distinct neighbours, positive lengths can put the first leaf ahead under Pauplin and behind under Fair Proportion. At any specified leaf, the scores agree for every positive weighting exactly on stars.

The [paper](docs/paper.pdf) and [source](docs/paper.tex) include the proof and statement map. See the [coefficient definitions](lean/Unrooted/Defs.lean), [proofs](lean/Unrooted/Sharp.lean) and [source notes](SOURCE_AUDIT.md).

## Reproduction

Install `checks/requirements.txt`. Run the graph, interface and archive checks from the package root.

```sh
python3 checks/verify.py
python3 checks/validate_package.py
python3 checks/build_bundle.py --check
(cd lean && lake build && lake env lean scripts/Audit.lean)
```

[Project configuration](submission/README.md) and [source archive](submission/source.tar.gz) include the independent comparison targets.
