# Exchange and exact taxon selection for weighted split diversity

Partial result for [Moulton’s problem on weakly compatible splits](../../../questions/bordewich2020.15.json). See the [paper](docs/paper.pdf) and [TeX source](docs/paper.tex).

On weakly compatible split systems with nonnegative weights, optimal diversity is discretely concave over positive selection sizes. A component exchange preserves the union and intersection and never reduces the combined score. Prescribed-size selection and nonempty optimization with a common price per taxon are polynomially equivalent. Exact algorithms apply at bounded circular deletion distance and when one side per split can be chosen so that each taxon occurs at most twice.

## Scope

* For weakly compatible splits, [exchange](lean/SplitDiversity/Exchange.lean) moves one unit of cardinality between selections. [Supporting prices](lean/SplitDiversity/Prices.lean) and [interpolation](lean/SplitDiversity/Interpolation.lean) allow recovery of any requested size from a price oracle. Efficient implementation of that oracle remains open. The restriction to positive sizes matters because the empty set and every singleton both earn zero.
* For general splits, the scan takes $O^*(10^t)$ time including order recovery, where $t$ is the minimum number of splits whose deletion allows a circular order. The [sparse matching algorithm](lean/SplitDiversity/Prizes.lean) includes noncircular weakly compatible examples. Incidence three gives hardness without the weak compatibility promise.

Lean proves the exchange, slope inequality, existence of a supporting price and interpolation of tied optima. It verifies the scan updates, rotation equivalence, matching and witness reductions, graph characterizations and exact-cover threshold. The paper supplies the price search, running times, external algorithm results and high-chromatic construction.

## Reproduction

Run from the package directory with Python 3, NetworkX and the pinned Lean toolchain.

```sh
python3 -B checks/verify.py
python3 -B checks/exchange.py
cd lean
python3 -B scripts/sync_challenge_defs.py --check
lake build
lake env lean scripts/Audit.lean
```

[verify.py](checks/verify.py) compares the scan and matching methods with direct enumeration and tests the graph and exact-cover reductions. [exchange.py](checks/exchange.py) checks the component swap for each split and recovers prescribed sizes using an exhaustive price oracle. It includes rational weights and ties.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness. The [comparison configuration](lean/palomar/SplitDiversity/comparator.json) and [statement map](lean/palomar/SplitDiversity/formalization.yaml) identify the targets.
