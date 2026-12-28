# Sharp local quartet cleaning with indivisible observation weights

**Solved · Literature · jiang2001.1.** Jiang, Kearney and Li asked for local edge cleaning independent of errors elsewhere. The Berry et al. cleaning and hypercleaning algorithms settle the original complete, unweighted case. Della Vedova and Wareham describe the O(n⁵) optimal local edge guarantee. Michael Hu's weighted HyperCleaning* method also computes support scores from observed weighted quartets. [Original question, p. 1960](https://doi.org/10.1137/S0097539799361683) · [Berry, §4.2, pp. 34–35](https://www.lirmm.fr/~vberry/Publis/hdr.pdf) · [Local cleaning comparison](https://doi.org/10.1093/bioinformatics/18.10.1297) · [Hu, §3.2](https://dspacemainprd01.lib.uwaterloo.ca/server/api/core/bitstreams/1bb28a32-e34f-426a-8760-c7ebcb70bca4/content)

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

On failure, the returned table demonstrates ambiguity. On success, use `decode(n, weights, budgets, table)` to build the least-resolved hierarchy from subsequent observations. The checks compare 2,640 pair/budget cases with full quartet-table enumeration, 100 family calibrations, 9,456 returned trees and 1,364 short partition-radius comparisons. [Solver](checks/clean.py) · [Independent checks](checks/verify.py)

## Lean and Palomar

All seven original public statements compile on the original Lean 4.37.0-rc1 and Mathlib pins. The whole-library audit checks 58 declarations using only standard axioms. The actual con-ron, NanoDa and Lean default kernels accepted the solution. Original definitions, proof bodies, target headers and pins are preserved byte for byte. [Verification](checks/kernel-verification.json) · [Source and statement fidelity](checks/target-fidelity.json) · [Source/model audit](docs/REPORT.md)

Lean proves the four-cell criterion, realizability and domination of abstract conflicting-row loads, the exact subset-sum interval, equal-budget equality and a generic family-compatibility logical equivalence. The concrete NNI witness, split-to-tree construction, full universal decoder theorem and complexity/hardness arguments are proved in the manuscript; the seven Lean targets certify their specified combinatorial core. The weighted extension remains **Claimed**, with a **Verified** formal artifact. This boundary does not change the historical literature answer. [Library](lean/WeightedCleaning/Results.lean) · [Challenge](lean/palomar/WeightedCleaning/Challenge.lean) · [Solution](lean/palomar/WeightedCleaning/Solution.lean) · [Metadata](lean/palomar/WeightedCleaning/formalization.yaml) · [Credits](docs/CREDITS.md)

From `lean`, reproduce the proof checks with:

```sh
lake build
lake env lean scripts/Audit.lean
lake env lean scripts/Routes.lean
lake env lake comparator --config=palomar/WeightedCleaning/comparator.json
```

Standalone branch `palomar/jiang2001.1-weighted-local-cleaning`, project root `lean/`.
