# Sharp local quartet cleaning with indivisible observation weights

**Literature · jiang2001.1.** Jiang, Kearney and Li asked for local edge cleaning independent of errors elsewhere. The Berry et al. cleaning and hypercleaning algorithms settle the original complete, unweighted case. Della Vedova and Wareham describe the O(n⁵) optimal local edge guarantee. Michael Hu's weighted HyperCleaning* method also computes support scores from observed weighted quartets. [Original question, p. 1960](https://doi.org/10.1137/S0097539799361683) · [Local cleaning comparison](https://doi.org/10.1093/bioinformatics/18.10.1297) · [Hu, §3.2](https://dspacemainprd01.lib.uwaterloo.ca/server/api/core/bitstreams/1bb28a32-e34f-426a-8760-c7ebcb70bca4/content)

**Claimed extension.** Each observed four-set has one resolved call and a positive integer reliability. For an explicit list of nominated edges with error budgets, we determine whether any possible call table can make two crossing splits pass. The exact test asks whether an interval contains a subset sum of their conflicting quartet weights. The first ambiguous common radius is the least maximum load in a two-way partition. Deciding universal recoverability is weakly coNP-complete even for two nominees on a complete table. Calibrated budgets guarantee a single output tree contains every true nominated edge meeting its own budget, independent of the error on all other edges. [Paper](docs/paper.pdf) · [TeX](docs/paper.tex)

## Run the certificate and decoder

Run the independent checks from this directory with Python 3.

```sh
python -B checks/verify.py
```

A split side is encoded as an integer bitset. A quartet is an increasing four-tuple. Codes 0, 1 and 2 select the mate of its first taxon at tuple positions 1, 2 and 3 respectively. Any missing quartet is omitted. This example uses three observed four-sets of weight three and two crossing splits.

```python
from checks.clean import calibrate, threshold

weights = {(0, 1, 2, d): 3 for d in (3, 4, 5)}
assert threshold(weights, 6, 3, 5) == 6
assert calibrate(6, weights, {3: 5, 5: 5}) is None
first, second, table = calibrate(6, weights, {3: 6, 5: 6})
```

On failure, the returned table demonstrates ambiguity. On success, use `decode(n, weights, budgets, table)` to build the least-resolved hierarchy from subsequent observations. The checks compare 2,640 pair/budget cases with full quartet-table enumeration, 100 family calibrations, 9,456 returned trees and 1,364 partition reductions. [Solver](checks/clean.py) · [Independent checks](checks/verify.py)

## Lean and Palomar

**Uncompiled Lean draft.** Seven public statements cover the four-cell criterion, realizability and domination of loads, the exact subset-sum interval, the equal-budget equality and the family compatibility logic. The paper contains the NNI and tree constructions and complexity results. The Palomar v0.4 schema, metadata contract, shared-definition synchronization and static source requirements passed. Compilation, Comparator and kernel audit remain pending. [Library](lean/WeightedCleaning/Results.lean) · [Challenge](lean/palomar/WeightedCleaning/Challenge.lean) · [Solution](lean/palomar/WeightedCleaning/Solution.lean) · [Metadata](lean/palomar/WeightedCleaning/formalization.yaml) · [Credits](docs/CREDITS.md)

Standalone branch `palomar/jiang2001.1-weighted-local-cleaning`, project root `lean/`.
