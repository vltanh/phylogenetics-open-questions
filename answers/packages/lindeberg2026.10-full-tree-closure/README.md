# Smallest generators of full LCA orders in phylogenetic networks

[The paper](docs/paper.pdf) answers the full-information question of [Lindeberg, Alfonsson, Moulton, Scholz and Hellmuth](https://doi.org/10.1016/j.tcs.2026.116114). Given the entire LCA order of a network, the decision problem for a minimum generator under classical DAG closure is NP-complete. Minimization is APX-hard. On the circuit orders used for hardness, it is APX-complete. The reduction uses rooted phylogenetic networks of height two with disjoint supported pairs and no ties between distinct defined labels.

An entire order records every comparison for which both LCAs are defined. The hard instances include pairs with no unique LCA. The result leaves the complexity of the restriction requiring every pair to have a unique LCA open.

| Input | Minimum number of comparisons |
| --- | --- |
| Order constructed from a simple cubic graph on $m$ vertices | $4m+\tau$, where $\tau$ is the minimum vertex cover size |
| Rooted tree with $n\ge 3$ leaves and $c$ distinct two-leaf clusters | $\binom n2-c$ |
| Tree with one or two leaves | $0$ or $1$, respectively |
| Network with all proper pair clusters except one, and $n\ge 3$ leaves | $\binom n2-1$ |

## Examples

Use Python 3.10 or later with the standard library.

```sh
python3 -B code/solve.py examples/cherry-polytomy.json
python3 -B code/cubic.py examples/k4.json
```

The [tree solver](code/solve.py) accepts a `tree` given by nested child arrays with string leaf names. It can instead read `leaves` and `full_order`. Each comparison consists of an ordered pair of labels, each a list containing one or two distinct leaf names. The solver checks the complete tree order and prints a minimum generator. The [polytomy](examples/cherry-polytomy.json) gives a minimum of eight.

The [reduction](code/cubic.py) accepts `adjacency` indexed from zero, a nonnegative vertex-cover threshold `k` and an optional cover meeting that threshold. Its output lists integer leaves, the full network order and the generator threshold. When given a cover it includes a generator and a cover decoded from it. With `approximate` set to `true`, it reports a $4/3$ approximation recovered from the full order alone and a $19/18$ approximation using the cubic presentation. Both guarantees refer to the size of the generator. For [the complete graph on four vertices](examples/k4.json) the minimum is nineteen. The [relation routines](code/relations.py) recognize arbitrary full orders, construct a network witness and test a proposed generator.

## Proof and checks

The [proof map](docs/FORMALIZATION.md) links the [TeX](docs/paper.tex) to the [Lean targets](lean/palomar/FullTreeClosure/Challenge.lean) and [proofs](lean/palomar/FullTreeClosure/Solution.lean). Lean establishes the reduction, cardinalities and closure semantics. The complexity conclusions use the cited hardness of cubic vertex cover and the running-time arguments in the manuscript. See the [source review](RESEARCH_NOTE.md), [verification instructions](VERIFICATION.md), [Comparator configuration](lean/palomar/FullTreeClosure/comparator.json), [source archive](palomar-source.zip) and [checksum](palomar-source.sha256).

The-Anh Vu-Le directed the research. The package is licensed under Apache-2.0.
