# Combining multifurcating trees with few coupled cluster requirements

**Result status: Partial.** For rooted multifurcating trees on one taxon set, the manuscript constructs a network in fixed-parameter time in the total reticulation budget and the number of undominated inputs specifying at least two proper nonsingleton clusters. A separate reduction applies when there are at least $2^k-1$ distinct binary inputs for budget $k$. The unrestricted rank-only construction remains open.

## Lean coverage

Lean, NanoDa and verified Con-Ron accepted eight targets. They verify domination, relaxation to individual clusters, the exact reticulation count, the upper bound on switchings, replication of bags with shared leaves, and extension of their bags by requirement vertices. Under the binary proper-clade cardinality bound, they also verify the cap on distinct binary inputs and the existence of one common switching for the unmatched inputs near that cap.

The manuscript supplies the switch normalization, local template equivalence and fixed-parameter construction using softwired-cluster representations, BUILD and bounded-treewidth model checking. The Python program enumerates components, ranks and switchings and reconstructs actual witnesses on small inputs.

## Reproduction

```sh
python3 -B checks/verify.py
sha256sum -c submission.sha256
sha256sum -c MANIFEST.sha256
(cd lean && lake build)
```

The standalone archive is `submission.zip`. The Lean toolchain is pinned to v4.36.0.
