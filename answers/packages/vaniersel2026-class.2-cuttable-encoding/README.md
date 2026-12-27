# Distances, quartets and embedded quarnets of cuttable networks

For every positive integer $q$, different binary $q$-cuttable networks can
have the same **unit shortest leaf distances**. A permutation of strings
gives alternative paths short enough to hide a change to the central
quartet. A separate construction on $4\max(q,2)$ leaves preserves both
the displayed quartets and shortest leaf distances under positive integer
edge weights. These statements compare graphs up to label-preserving
isomorphism.

The positive distance result uses a promise. Cut long chains of vertices
carrying leaves. Eligible short distances in the remaining forest must
cover its branch points and locate its retained markers.

For **embedded quarnets** the observation consists of every simple binary
network on each four-leaf subset displayed by subdivision, without a
level bound. For at least four leaves, the paper derives reconstruction
for every positive $q$ against arbitrary binary competitors. The
recursively induced quarnets suffice in the convention requiring
nonempty distinct bridge splits, including every 2-cuttable input.
Lean proves reconstruction from the resulting
branch, length, order and placement data. Extracting those data from raw
display sets is a graph argument in the paper. This distinction matters
when a reduction discards blobs with two incident bridges. The
[restriction tests](checks/induced.py) exercise deletion order and
unlabelled branches.

- [Catalogue question](../../../questions/vaniersel2026-class.2.json)
  and [source review](docs/RESEARCH.md)
- [Paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Proof map and scope](docs/FORMALIZATION.md), [Lean project](lean/README.md)
  and [comparison targets](lean/palomar/CuttableEncoding/comparator.json)
- [Archive contents and checks](SUBMISSION.md)

## Reproduce the examples

Run the synthetic checks with Python 3.10 or later from this directory.

```sh
python3 -B checks/verify.py
```

[The reconstruction program](src/shortest_reconstruction.py) exposes
`recover(labels, matrix, threshold)`. Labels are distinct integers and
the matrix is a dictionary mapping each sorted pair of different labels
to its unit shortest distance. Supply the promised threshold $L\ge2$ in
edges. The output is an undirected edge set with the same leaf labels
and fresh integer names for internal vertices. The routine assumes
the conditions of Theorem 2, including distinct leaf neighbors. It does
not recognize the promise.

[The examples](checks/verify.py) compare reconstructed graphs by exact
adjacency after matching vertices, enumerate displayed quartets and
compute shortest distances directly. [The unit checks](checks/unit.py)
exercise the word construction and a finite field example with actual
binary trees, labelled tips and shortest paths. [The restriction
checks](checks/quarnets.py) compare graph reductions with word
restrictions and expansions. [The kernel checks](checks/kernels.py)
recompute the walk convolution and align the ends of marked edges in
connected and disconnected forests.
