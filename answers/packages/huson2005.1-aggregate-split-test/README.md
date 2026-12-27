# Testing incompatible phylogenetic signal with bounded sites and circular split scores

[Huson and Bryant](https://doi.org/10.1093/molbev/msj030) ask how to improve the efficiency and power of confidence networks and tests for incompatible signal. The [paper](docs/paper.pdf) answers `huson2005.1` under explicit sampling laws. The result is **Claimed** within the scope below.

* For independent bounded sites, accumulate pair means once. A single confidence region gives an adaptive quartet test and simultaneous circular weight intervals for every order representing the population distance. Dependence within sites is unrestricted.
* For a fixed circular order and additive split scores, a cubic triangulation algorithm minimizes the positive energy left outside a compatible set. The worst-case null size is exact for any specified joint noise law. Independent standard Gaussian errors give a binomial mixture of chi-square laws and a compact confidence set of weighted trees.
* For a common nonnegative standardized mean, the Gaussian detection scale is `1/n` on `n` taxa. At a common shift of 0.1 on 1,024 taxa and a 5% worst-case size, the finite bounds give aggregate power above 99.2% and incompatible-pair power below 0.17%.

The comparison concerns dense signals in the independent Gaussian experiment. Nonlinear distance correction, bootstrap approximation, and postselection inference for fitted NeighborNet weights require additional assumptions.

## Example

From the package root with Python 3.10 or later, compare distances in a balanced sample from crossing binary cuts and evaluate the separate Gaussian power bounds.

```python
import sys
sys.path.insert(0, "checks")
from sites import hamming, pair_loads, panel_test
from statistic import illustrative_bounds

panel = [(0, 1, 2, 3)]
prior = pair_loads(panel, [1])
distance, length = hamming(["0101", "0110"] * 256)
gap, threshold, reject = panel_test(distance, length, .05, panel, [1], prior)
print(gap, threshold, reject)
print(illustrative_bounds(1024, .1, .05))
```

## Files

* [TeX](docs/paper.tex), [scope](docs/REPORT.md), [credits](docs/CREDITS.md)
* [Lean instructions](LEAN.md), [proof map](docs/FORMALIZATION.md), [statement table](docs/theorem-map.tsv)
* [Executable checks](checks/verify.py), [verification guide](docs/VERIFICATION.md)
* [Comparator](lean/palomar/AggregateSplits/comparator.json), [formalization metadata](lean/palomar/AggregateSplits/formalization.yaml)

The-Anh Vu-Le · [Apache License 2.0](LICENSE)
