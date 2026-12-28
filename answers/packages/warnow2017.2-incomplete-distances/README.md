# Sharp reconstruction guarantees from incomplete tree distances

Partial answer to [warnow2017.2](../../../questions/warnow2017.2.json). The input gives dissimilarities on selected leaf pairs. The model assumes that every supplied value is within ε of the corresponding path length in a positive binary tree with internal edges of length at least λ.

| Observation condition | Guarantee | Sharp error range |
|---|---|---|
| Complete data | Uniform topology recovery | ε < λ/2 |
| Missing pairs form a nonempty matching | Uniform topology recovery | ε < λ/4 |
| The true tree has anchor coverage | Topology recovery by sorting similarities | ε < λ/3 |
| Only the true tree must have anchor coverage | Every positive binary tree fitting the same observations has the same topology | ε < λ/6 |

A mask identifies every binary topology from exact distances precisely when the missing pairs form a matching. Anchor coverage means observing every distance to a reference leaf and a pair crossing the children of every internal clade when rooted at its neighbor. On a given tree this can use just 2n−3 pairs. Under that promise, exact data recover the edge lengths too.

The last two guarantees ask different questions. At ε = λ/6 the anchor estimator still reconstructs a covered tree, while an uncovered tree can already explain the same noisy distances. These guarantees leave arbitrary noisy masks and pooled internode distances from varying trees open.

The [certificate](checks/reconstruct.py) uses only the observations and an error budget. When the nonanchor graph is connected, the anchor pairs are present and every internal merge gap exceeds 3ε, all fitting positive binary trees have the returned topology. The test can abstain and does not certify existence.

## Reproduction

Use Python with PyYAML and the pinned Lean toolchain. The [manuscript](docs/paper.pdf) and [TeX](docs/paper.tex) give the constructions and sampling bounds. The [proof map](docs/REPORT.md) explains the correspondence with Lean. The [reference estimators](checks/reconstruct.py) and [checks](docs/EXPERIMENTS.md) use the Python standard library. The standalone [archive](submission.zip) contains the formalization, manuscript and checks.

Run the following from this directory.

```sh
python3 checks/verify.py
python3 lean/scripts/sync_targets.py --check
python3 checks/package.py --check
sha256sum -c MANIFEST.sha256
(cd lean && lake build)
python3 checks/comparator.py
```

The pinned build and axiom audit pass. Local Comparator accepts the Solution with Lean, NanoDa and verified Con-Ron. Only the independent Challenge contains proof placeholders. The [Comparator configuration](lean/palomar/IncompleteDistance/comparator.json) and [metadata](lean/palomar/IncompleteDistance/formalization.yaml) specify the checked statements.

See the [credits](docs/CREDITS.md) and [license](LICENSE).
