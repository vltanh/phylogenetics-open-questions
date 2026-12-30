# Minimum contemporaneous replacements without a species ranking

The [paper](docs/paper.pdf) answers [maddison1997.1](../../../questions/maddison1997.1.json) for rooted binary trees with one sampled gene per species. All transfer endpoints must coexist in a single chronology. The search optimizes over rankings. Optional unsampled lineages cost nothing, and each transfer costs one.

## Count replacements

Use Python 3.11 or later. Each tree in the [example](checks/example.json) is a taxon string or a pair of subtrees. The species and gene leaves must agree and each label must be distinct within its tree.

```sh
python3 -B checks/transfer.py checks/example.json
python3 -B checks/transfer.py checks/example.json --ghosts
python3 -B checks/transfer.py checks/example.json --bound 1
python3 -B checks/verify.py
```

The [search](checks/transfer.py) returns the minimum, the full species tree, recipient and donor edges in backward order and a compatible gap for each vertex. A branch is named by the descendants of its younger endpoint. The gap is the number of transfers preceding the vertex when tracing back in time. An explicit budget below the minimum returns `above`. Without a budget all instances admit an answer. The example costs two on sampled branches and one with an extra outgroup.

The executable explores ordered endpoint choices and can be expensive. The paper derives a separate fixed-parameter algorithm using a bounded-width display graph. The model is for one genealogy. There are no additive transfers, independent copy losses or duplications in the objective.

## Verification

[Paper source](docs/paper.tex) · [Proof scope](docs/FORMALIZATION.md) · [Theorem map](docs/theorem-map.tsv) · [Replay](SUBMISSION.md)

Wayne P. Maddison posed the question in [Gene trees in species trees](https://doi.org/10.1093/sysbio/46.3.523). The [dated model](../maddison1997.1-dated-transfer/README.md) has a different set of allowed moves.
