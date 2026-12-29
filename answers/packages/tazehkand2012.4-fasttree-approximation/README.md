# Sharp worst-case guarantees for FastTree on rooted triplets

[Paper](docs/paper.pdf) · [Source](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md)

**Claimed for `tazehkand2012.4`.** This result concerns [Algorithm 1 of Tazehkand, Hashemi and Poormohammadi](https://doi.org/10.3390/a6030396). For each rooted triplet the algorithm adds one to the close pair and subtracts one from each crossing pair. It sorts all pairs once, including those whose score was never touched. Equal scores admit any order.

## Fraction of the optimum retained

Every tie order recovers the full triplet relation of a binary source tree on reflective data. For nonempty general inputs on their own leaf set, the sharp worst-case values are

| Leaves | Minimum ALG/OPT |
| --- | --- |
| 3 | 1 |
| 4 | 1/3 |
| At least 5 | 0 |

With a separate species list, an unused taxon allows zero on four leaves. From six leaves, zero is possible with every leaf used and at most one orientation per observed three-element set.

For compatible data on `3n+1` leaves, a caterpillar displays all requests of the anchor family. Every tie order keeps precisely the boosters, a fraction `3(3n+1)/(n²+6n+5)`. Even optimal tie breaking gives no constant approximation factor.

## Examples

```sh
python3 -B fasttree.py --zero 6
python3 -B fasttree.py --family 5
python3 -B fasttree.py --input examples/family-5.json --seed 7
```

The zero example prioritizes core pairs among tied scores. It displays no requests while its optimum witness displays four. The family parameter counts main leaves. The JSON format uses distinct string labels in `taxa` and requests `[x,y,z]` for the close pair `x,y` in `triplets`. Use `--emit-input` for the instance and `--allow-unused` to permit listed taxa absent from all requests.

Lean proves the prefix and display criteria, reflective recovery, the compatible obstruction and a zero-score ranking with its exact optimum. For the small cases Lean bounds competing trees from the relabelled score table and verifies the optimum witnesses. The reduction to the possible initial edges, the graph representation and mutable union operations are explained in the paper.
