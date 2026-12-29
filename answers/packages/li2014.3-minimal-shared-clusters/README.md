# Minimum shared sibling unions and longest cluster sequences in linear time

[Paper](docs/paper.pdf) · [Source](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md)

**Claimed for `li2014.3`.** A shared cluster in rooted trees with soft polytomies is the same descendant set of selected siblings in each tree. Every longest sequence of contractions uses inclusion-minimal choices at every step, and conversely. Every such sequence makes exactly the same mergers of more than two current leaves.

The [compact solver](compact.py) finds an initial minimum with nonnegative integer weights and a longest sequence minimizing current leaf count at each step. Its decomposition takes linear time and space on a pair of indexed trees. For `m` trees on `n` leaves the bound is `O(m² n)`. The [direct solver](checks/solver.py) compares child partitions at all parent pairs and can display the extracted tree pieces.

## Example

```sh
python3 -B compact.py checks/example.json
python3 -B compact.py checks/weighted_example.json
python3 -B checks/solver.py --sequence checks/example.json
```

An object contains `left` and `right` or a nonempty list `trees`. A leaf is a nonempty string. An internal node is a list of at least two children. The same labels occur exactly once per tree. Optional `weights` assign a nonnegative integer to every label. They affect only the initial minimum, with cardinality breaking ties.

In the example, `e` and `f` can merge first. The other leaves `a,b,c,d` must eventually merge together in one step. If those leaves have zero weight, this forced merge becomes the cheapest initial choice. The cardinality schedule still starts with the pair.

## Output

`taxa` lists leaves in index order. In `steps`, each row gives the current leaves selected by a contraction. Index `n+i` denotes the output of row `i`, with indices starting at zero. The final residual pair counts as a step when nontrivial. The singleton case has no steps and no minimum.

The separate `decomposition` array uses its own row numbering under the same convention. A free node permits pairings among its completed children and their aggregates. A forced node joins all its completed children at once. If their arities are `a`, the optimum length is `n−1−Σ(a−2)`, with the sum taken over forced nodes alone. The initial `minimum` gives original labels.

[Lean](lean/SharedClusters.lean) verifies the structural statements, quotient semantics, exact length and graph criteria. The [paper](docs/paper.tex) gives the array algorithms, operation counts and compact output convention. See the [source notes](SOURCE_NOTES.md) for the scope of the question.
