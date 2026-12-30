# Reference frequencies in bi-rooted quartet consistency

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Sources](docs/SOURCE_AUDIT.md) · [Formalization](docs/FORMALIZATION.md) · [Local checks](SUBMISSION.md)

**Claimed** for [ng2000.2](../../../questions/ng2000.2.json). If every listed label occurs, both references cannot have sublinear frequency on an unbounded family. Requiring only one rare reference permits NP-completeness. If unused taxa count toward the bound, even simultaneous rarity permits NP-completeness.

## Frequency bounds

Each quartet contains at least one of the reference labels `x,y`. Write `R` for the larger frequency, `r` for the smaller and `n` for the number of labels. In the active convention every listed label occurs. Then `6R ≥ n−2`. Every such input with `6R ≤ n` is consistent, and inconsistent inputs exist at `6R = n+1` for unbounded sizes.

| Parameter | Polynomial time | NP-complete restriction |
|---|---|---|
| Active slack `Δ = 6R+2−n` | `Δ = O(log n)` | `Δ^d ≤ n` |
| Active rare frequency | `r = O(log n)` | `r^d ≤ n` |
| Ambient larger frequency | `R = O(log n)` | `R^d ≤ n` |

The exponent `d ≥ 1` is any fixed integer. Hardness holds with exactly one reference per record. In the rare-reference row it holds even when every ordinary pair co-occurs and every ordinary frequency is at least `n²/16`. Under ETH a polynomial algorithm is impossible in each row for an upper bound `f(n) = ω(log n)` computable in time polynomial in `n`. This conditional statement concerns bounds that grow uniformly faster than the logarithm.

## Solver

The [solver](checks/solve.py) takes a JSON label count `n` and a list `quartets`. Labels run from zero to `n−1`, references are 0 and 1, and `[a,b,c,d]` denotes `ab|cd`. The default requires every label to occur. Pass `--ambient` for unused labels. The program rejects repeated resolutions up to pair symmetry.

```sh
python3 -B checks/solve.py checks/example.json
python3 -B checks/solve.py checks/example.json --expand balanced --steps 10
python3 -B checks/solve.py checks/example.json --expand dense --steps 2
```

The [example](checks/example.json) has a displaying tree. Its reduced labels are 0 through 4. The output lists the root and child pairs, with internal node `n+i` having the children at index `i`. Expansions return the full quartet list. The `balanced` construction preserves slack, `dense` preserves the frequency of 1, `anchor` links fresh pairs to a fixed ordinary label, and `ambient` adds unused labels.

With `k` retained labels, the table uses `2^k` entries and considers at most `3^k` candidate splits. Dense expansion can make the table large. Balanced expansion adds private labels outside the table.

## Proof boundary

Lean verifies the tree operations, incidence identity, equivalent reduction, exact decision procedures, table bounds, obstruction family, expansion formulas and linear encoding of clauses into Betweenness. The [source audit](docs/SOURCE_AUDIT.md) identifies the published results behind the complexity deductions. The unrooted interpretation, programming costs, NP-completeness and ETH deductions are in the paper. The [tests](checks/verify.py) compare executable Lean results with independent tree and constraint checks.
