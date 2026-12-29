# Inferring the tree of blobs under correlated inheritance

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Research context](RESEARCH.md) · [Lean statements](lean/palomar/CorrelatedToB/Challenge.lean) · [Proof map](docs/FORMALIZATION.md) · [Local checks](SUBMISSION.md)

For the [TINNiK extension question](https://doi.org/10.1186/s13015-024-00266-2), quartet concordance factors identify the reduced unrooted tree of blobs of binary networks at every fixed positive length vector and almost every vector of inheritance probabilities. This applies to displayed trees, the coalescent under common inheritance, finite mixtures of displayed trees and vertex-specific Dirichlet coalescents, and an arbitrary fixed Borel distribution on the coalescent correlation vector. The mixture uses common edge lengths and base inheritance probabilities. The estimator needs neither the weights nor the correlations.

With independent loci, the likelihood ratio star and cut tests followed by B-quartet inference, distance reconstruction and contraction return this tree with probability tending to one. The result allows predetermined missing taxa when the number of observations covering each quartet tends to infinity. A supported detectable law suffices for consistency at a particular parameter. The proof includes the displayed tree boundary where every observation gives exactly the same resolution on a cut.

## Evidence and scope

The [formalization](docs/FORMALIZATION.md) is AI reviewed and Lean verified. It uses the [TINNiK library](https://github.com/formal-phylogenetics/lean4-tinnik/tree/cee2f603aaceb5abacdd70a1fab7920520254e4b) and its pinned dependencies for the underlying network, coalescent, graph and statistical results. The model is for observed gene trees. The precise mathematical test uses a closed simplex, a strict Gaussian tail, any maximum likelihood selection and an exact tree builder. Software branches for small counts and gene tree estimation from sequences have separate behavior.

## Exact quartet calculations

```sh
python3 -B checks/cf.py checks/cherry.json
python3 -B checks/cf.py checks/sunlet.json
python3 -B checks/verify.py
```

The [evaluator](checks/cf.py) takes a rooted binary network and four selected leaves. Each edge field `x` is the rational survival probability $e^{-\ell}$. At each hybrid, `gamma` is the probability of the second parent in edge input order. Supply either `rho` keyed by hybrid with missing entries defaulting to zero, or a `mixture` of such vectors and nonnegative rational weights summing to one. For taxa $a,b,c,d$ the output order is $ab\mid cd$, $ac\mid bd$, $ad\mid bc$. The evaluator handles coalescent components including common inheritance. The [independent checker](checks/genealogy.py) follows all mergers and computes the quartet from the completed rooted tree.
