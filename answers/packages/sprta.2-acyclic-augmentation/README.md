# Tree-based network summaries of SPRTA placements

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Research context](docs/RESEARCH.md) · [Proof map](docs/FORMALIZATION.md) · [Local checks](SUBMISSION.md)

**Claimed** for [sprta.2](../../../questions/sprta.2.json). A rooted binary maximum-likelihood tree with $n$ taxa and $m$ retained SPRTA alternatives has a tree-based summary with $n-1+m$ reticulations. It displays the backbone and each proposed single SPR, including moves of internal clades. The proof gives simultaneous switchings for disjoint moved clades with destinations outside their union. A family of independent triple choices has at least $2^k$ distinct displayed trees on $3k+1$ leaves.

## Build a network

The [builder](algorithm/summary.py) reads a rooted binary [Newick tree](algorithm/example.nwk) with distinct names at every vertex, including the root, and a [MAPLE-format TSV](algorithm/example.tsv). From this directory run

```sh
python3 -B algorithm/summary.py algorithm/example.nwk algorithm/example.tsv --threshold 0.1 --lower-only
python3 -B algorithm/summary.py algorithm/example.nwk algorithm/example.tsv --threshold 0.1 --lower-only --display 1
python3 -B algorithm/summary.py algorithm/example.nwk algorithm/example.tsv --threshold 0.1 --lower-only --display 2 3
```

The example is synthetic. A MAPLE `supportTo` pair `x:p` on the `strain` row `y` proposes moving the clade at `x` onto the branch above `y` with support `p`. The branch above the root is the stem. The threshold is positive and inclusive. The optional `--lower-only` filter requires the alternative score to be strictly below the original `support` at `x`. Scores are read as exact rationals. The tree and table must name the same branches for retained moves. Resolve multifurcations and match clade names explicitly before use. Branch lengths and bracket comments do not affect the topology.

The JSON result includes the topology, scored move records and a topologically ordered gate list. Each `[v,p]` gives an edge from support parent `p` to vertex `v`. A row `[v,p,q]` permits extra parent `q` instead. The planted stem is `#`. Upper tips `U:` are unary markers on the taxon paths. Suppress them for the binary graph. The terminal map supplies the taxon labels. Every move has a zero-based index in filtered input order and an arc from its `T:` split to its `H:` merge. The unscored `M:` merges collect the chosen clades in a shared lower copy of the tree.

Use `--display` with no indices for the backbone, or supply indices to read a compatible batch as Newick. Move 1 in the example regrafts clade `x` above `c`, giving `(('c',('a','b')),'d');`. The first pair of internal proposals would cause a cycle as direct arcs. The network displays each separately. Moves 2 and 3 are compatible and give `(('c','a'),('d','b'));`. The reader rejects conflicts outside the batch guarantee. Other switchings may display additional trees or repeat a topology. Scores compare placements of a particular clade and do not define joint tree probabilities.

## Fixed attachment points

The [retention solver](algorithm/retain.py) accepts a subdivided backbone and weighted direct arcs in [JSON](algorithm/example.json). The tail is on the destination branch and the head is on the moved branch. Use unique identifiers and nonnegative rational weights.

```sh
python3 -B algorithm/retain.py algorithm/example.json
```

A proposal interacts with another if the first head reaches the second tail in the backbone, allowing a zero-length walk. The selected augmentation is acyclic exactly when the induced interaction graph is. Maximum weight retention is NP-hard even for individually legal pendant placements with fixed ports and unit weights. The exact solver optimizes each strong component by a sink recurrence. The example retains weight 13 by dropping the weight 4 link. With free pendant order, placing outgoing ports first allows all legal links.

## Verification

The draft is AI reviewed and Lean verified within the [proof map](docs/FORMALIZATION.md). Lean checks the gate incidences and acyclicity, recursive switching and regraft topologies, fixed-port reductions and optimality from the component tables. The manuscript explains the correspondence between the gate and circuit representations, graph suppression, time bounds and complexity transfer. The [independent checks](checks/test_summary.py) include direct tree surgery and a Lean execution comparison on the synthetic input.

[Challenge](lean/palomar/SprtaAugmentation/Challenge.lean) · [Solution](lean/palomar/SprtaAugmentation/Solution.lean) · [Comparator](lean/palomar/SprtaAugmentation/comparator.json) · [Source archive](palomar-source.zip) · [License](lean/LICENSE)
