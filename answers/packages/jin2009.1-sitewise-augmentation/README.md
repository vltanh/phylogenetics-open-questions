# Fixed-tree sitewise parsimony augmentation is NP-complete

The draft answers [jin2009.1](../../../questions/jin2009.1.json) for a variable transfer budget and the original temporal existing-vertex model. The reduction uses binary sites on a height-two multifurcating tree determined by the number of vertices in the source graph. Each site can use its own switching. The exact minimum transfer count at the absolute sitewise score lower bound is the number of graph edges plus the minimum vertex-cover size. Minimizing that transfer count is APX-hard.

The [manuscript](docs/paper.pdf) provides the complexity arguments and the [formalization scope](docs/FORMAL_SCOPE.md) identifies the verified finite reductions. The [primary sources](docs/SOURCES.md) describe the model and related published results.

- `python checks/verify.py` checks port DAGs, Sankoff site scores, and augmentations allowing leaf targets.
- `python checks/independent.py` verifies the exact budget identity by enumerating undirected overlays.
- `python checks/package.py --check` verifies the [standalone source archive](submission/palomar-source.tar.gz) and [SHA-256](submission/SHA256SUMS) from the checkout.
