# A deep-coalescence lower bound for general binary phylogenetic networks

[Manuscript](docs/paper.pdf) · [Source](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md)

**Claimed for `wawerka2021.2` and `wawerka2022.2`.** The [source question](docs/source-audit.md) asks how to detect disappearing tree vertices so a reconciliation lower bound remains valid on general binary networks.

A visit to a branch can cost an extra edge only if that branch remains after pruning and unary suppression. When a path follows one child of a binary fork, the other child is compulsory precisely when it has a unique parent and lies on every root path to some taxon. Testing this condition gives the largest universally valid local charge. The dynamic program minimizes the resulting score over all unfolded gene-tip assignments.

## Try the examples

Run from this directory with Python 3.12 or later. The calculators use the standard library.

```sh
python3 -B checks/bound.py checks/network.json
python3 -B checks/bound.py checks/gap.json
python3 -B checks/solver.py checks/example.json
```

The [source example](checks/network.json) has lower bound zero. The returned switching prunes `x`, suppresses `t` and attains the bound. The [strict example](checks/gap.json) has the same lower bound but optimum displayed cost one. Each of the two branches can disappear separately. Suppressing both would disconnect `c`.

The [input and output guide](docs/usage.md) explains the trace and its certificate. A passing certificate for a minimizing trace exhibits an optimal displayed tree. Failure only rules out this particular trace at its score.

## Formal results

The [Lean program](lean/SwitchingPruning/DPDefs.lean) evaluates the bound and checks a supplied legal trace. [Proofs](lean/SwitchingPruning/Result.lean) cover its outputs, including repeated labels and partial taxon sampling. The [subdivision theorem](lean/SwitchingPruning/SpanResult.lean) covers the definition of display by a subgraph. [Python](checks/bound.py) uses dominator preprocessing and constructs a minimizing trace.

A [prescribed pruning query](checks/solver.py) is feasible exactly when deleting the requested vertices leaves every taxon reachable. [Optimizing marked weight](lean/SwitchingPruning/Reduction.lean) before unary suppression is NP-hard and APX-hard, even for binary reticulation-visible networks with leaf children at all reticulations. This auxiliary objective concerns the survival of marked vertices.

See the [Challenge](lean/palomar/SwitchingPruning/Challenge.lean), [Solution](lean/palomar/SwitchingPruning/Solution.lean), [metadata](lean/palomar/SwitchingPruning/formalization.yaml) and [credits](docs/CREDITS.md).
