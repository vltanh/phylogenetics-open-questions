# Simple dense triplet hardness

The variable-cap problem is NP-complete even on a union of two complete binary tree profiles for which every reduced witness is simple. Van Iersel and Kelk's published cluster-restricted argument already gives optimization and approximation hardness. The paper adds a single-instance threshold reduction using at most twice the original taxa and an exact hidden-source algorithm parameterized by the number of ambiguous cells.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Literature and checks](docs/REPORT.md) · [Standalone Palomar](lean/palomar/SimpleTriplets/formalization.yaml)

```shell
python3 checks/verify.py
python3 checks/verify_hidden.py
```

Trees are binary tuples with integer leaf labels. `convert(a,b,m=2)` returns two prime source trees. Their positive table is the union of `triplets` on the two outputs. `recover(X,rows)` recognizes hidden two-tree input, and `simple_optimum(X,rows)` returns the optimum and a pair of source trees on the prime promise. Witness construction by carrying embeddings through the cost recursion is proved in the manuscript. Lean compilation is deferred and all four formal proofs are unfinished.
