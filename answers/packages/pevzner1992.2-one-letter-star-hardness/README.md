# Optimal star guides are hard even for binary words of weight two

[Paper](docs/paper.pdf) · [Source](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md)

**Claimed for `pevzner1992.2`.** For every fixed `ℓ ≥ 4`, finding Pevzner's optimal communication-weighted star is NP-hard, and deciding a cost threshold is NP-complete. Even if the optimal center and an optimal alignment for every guide are supplied, choosing the groups remains hard.

The binary construction uses distinct equal-length words with exactly two ones each, at most `ℓ + 1` ones per column and length at most `3(k−1)` for `k` rows. Substitution, insertion and deletion all cost one. The ungapped alignment minimizes every pair cost. For distinct equal-length binary words of weight at most one, any grouping around a minimum-weight word is optimal.

## Why grouping is hard

The input to the reduction consists of triples in which each element occurs exactly three times. Layers give a uniform exact cover problem for `r = ℓ−1`. Each incidence or private edge becomes a word marked at its two endpoints. A clique of mutually close words is a star of edges. Each private edge forces a block, leaving exactly one incidence per element for the blocks at the chosen sets. The center word uses a missing incidence. It minimizes the spoke sum uniquely, and a center exchange preserves the strict advantage in the full score.

[Generate the instances](reduction.py) in the worked example from the package root.

```sh
python3 -B reduction.py examples/positive.json
python3 -B reduction.py examples/negative.json
python3 -B reduction.py --zero examples/positive.json
```

An input object contains `r` and `triples`. Elements have consecutive zero-based indices. Each triple has distinct entries and the family is indexed, so identical triples may have different indices. The output lists the words starting with the designated row, and the decision threshold for **twice** the communication score. The center is free to vary. The option `--zero` uses a zero word for the designated row. In this variant every optimal alignment has identical row placements.

## Objective and scope

For `N = k−1` leaves, a guide has blocks of `r` leaves. Spokes have communication weight `N−r+1`, within-block edges weight one. Using a center of minimum total pairwise edit distance gives a weighted-cost approximation factor `N/(N−r+1)`. Exact optimization over a bounded number of rows gives an efficient polynomial-time approximation scheme for fixed `ℓ`. A fully polynomial scheme would imply P = NP.

The [one-letter theorem](lean/StarGuide/Main.lean) uses a supplied metric on a growing alphabet with positive costs in `[D,D+2]` for any fixed integer `D ≥ 2`. The binary theorem uses one fixed metric. The ordinary sum of pairs is easy on both families. See the [source notes](SOURCE_NOTES.md) for Pevzner's objective and the balanced-family guarantee for ordinary alignment.

Lean verifies the finite reductions, alignment bounds and median inequality. External complexity theorems, runtime arguments and the Python implementation are outside Lean.
