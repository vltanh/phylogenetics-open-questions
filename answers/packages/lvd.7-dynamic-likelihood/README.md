# Updating conditional phylogenetic likelihoods after topology edits

The [manuscript](docs/paper.pdf) answers the algorithmic part of [the LvD topology-edit question](https://arxiv.org/abs/2601.19064v1). A dynamic top tree retains the one- and two-boundary conditional likelihood tables with worst-case logarithmic arithmetic in tree size for a supplied link, cut or factor edit. The reference code uses a rooted link-cut cache with an amortized update bound. The comparison with [adaptive exact inference](https://jmlr.org/papers/v12/sumer11a.html) gives an alternative published route through width-one elimination trees.

Run the example and exact checks with Python 3.10 or later and the standard library.

```sh
python3 examples/nni.py
python3 checks/verify.py
```

The reference module maintains one pattern at a time. Supply the state alphabet size, vertex unary likelihoods, and a directed transition matrix for each edge. Include the root prior in the root's unary factor. A cut returns the removed parent and matrix, which can be used when reversing a trial edit. The caller supplies the factors for new edges.

The [review](docs/REPORT.md) describes the source and computational scope. The [Lean proofs](lean/DynamicLikelihood/Verified.lean) cover the conditional and preferred-path identities and the finite bounds used in the algorithm. The dynamic data structure theorems and running-time claims are manuscript results. Comparative timings on alignments remain open.

```sh
cd lean
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
```
