# Editing directed Fitch graphs on tournaments

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Sources](docs/SOURCE_AUDIT.md) · [Formalization](docs/FORMALIZATION.md) · [Local checks](SUBMISSION.md) · [Addition and deletion](../README.md)

**Claimed** for editing in [gei2017.1](../../../../questions/gei2017.1.json). Let `m` be the least weight of backward arcs in a permutation of a tournament. With pair prices that agree on both directions, an optimal permutation gives a directed Fitch graph with the following costs.

| Criterion | Minimum |
|---|---|
| Sum of insertion and deletion prices | `2m` |
| Larger of the insertion and deletion prices | `m` |

Separate caps `j,k` require `2m ≤ j+k` and suffice when `m ≤ min(j,k)`. These tests agree when the caps differ by at most one. With unit prices, both total-budget and equal-cap editing are NP-complete already on tournaments. The known feedback arc approximation scheme on tournaments gives an approximation scheme for both objectives.

The rounding argument applies to every graph class containing all transitive tournaments and contained in the directed cographs. It gives a total order of no greater cost for each candidate. Rounding a supplied cotree takes quadratic arithmetic time. Finding a globally optimal order is NP-hard.

## Round a candidate

```sh
python3 -B checks/solver.py checks/example.json
```

The [example](checks/example.json) is a directed cycle with a bidirected join as candidate. Its total price equals that of the rounded order. The [solver](checks/solver.py) reads a tournament matrix, a binary cotree and optional symmetric nonnegative integer weights. Represent a leaf by its zero-based index and a fork by `[mode, left, right]`. Modes are `parallel`, `series`, `forward` and `backward`. The output gives the candidate cost and the order with its total cost, insertion and deletion prices and feedback weight.

## Verification

**AI reviewed and Lean verified.** The [proof map](docs/FORMALIZATION.md) covers marked-address trees, binary trees, Fitch cotrees, permutations and the price and optimization statements. The [companion manuscript](../docs/paper.pdf) gives the separate hardness results for arc insertion and arc deletion.
