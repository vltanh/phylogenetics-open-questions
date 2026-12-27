# Balanced confidence networks from independent sites and Gaussian contrasts

[Huson and Bryant](https://doi.org/10.1093/molbev/msj030) ask for a confidence network with the requested simultaneous coverage and equal marginal coverage for the split weights. The [paper](docs/paper.pdf) gives finite-sample constructions without bootstrap resampling. The catalogue result for `huson2005.2` is **Claimed** under the sampling models below.

* **Independent sites.** Assign disjoint trials to the splits. A monotone score with expectation one half at the true weight yields a fair count there. Invert its randomized rank for exact marginal coverage, with the marginal level chosen so its product is the desired joint level. Examples include bounded pattern frequencies, signed mismatch contrasts and logarithmic distances from nonnegative similarities. For a positive signal in these examples, a bound on the chance of retaining zero decays exponentially with the allocated trial count.
* **Gaussian measurements.** Independent, jointly Gaussian score vectors have known relative precisions and unknown split covariance, possibly singular with positive diagonal. Disjoint studentized groups of contrasts give exact balance without known variances. Fixed scales use all the contrasts individually. They give exact joint coverage, with a sharp criterion for marginal balance.

All positive target splits must be represented. Zero coordinates stay in the full network. Recomputing the order or dropping constraints after looking at the inference data can invalidate containment guarantees.

## Reading and verification

[TeX](docs/paper.tex) · [Scope](docs/REPORT.md) · [Python checks](docs/VERIFICATION.md) · [Lean](LEAN.md) · [Proof map](docs/FORMALIZATION.md) · [Credits](docs/CREDITS.md)

The [archive](palomar-source.zip) and [checksum](palomar-source.zip.sha256) cover the standalone manuscript, executable checks and Lean package.

From the package root, run

```sh
python3 -B code/check.py
python3 -B checks/verify.py
```

## Examples

Run in `code/` with Python 3.10 or later. Each column lists characters in the same fixed taxon order. This small example illustrates the interface. The effective sample size is the number of trials allocated to each split.

```python
from random import Random
from sites import circular_sites
from intervals import grouped_intervals

columns = ["AACC", "CACA", "CCCC", "CCAA", "CCAC", "GGCC", "GCCC", "ACCC"]
box = circular_sites(columns, rng=Random(5))
print(box[0, 2].contains(0))
print(box[0, 2].enclosure(60))

rows = [[0.4, 0.8], [0.1, 0.7], [0.5, 0.3], [-0.2, 0.1], [0.3, 0.6], [0.9, 0.4]]
intervals, rank, critical = grouped_intervals(rows, r=1, alpha=0.4, rng=Random(4))
```

[sites.py](code/sites.py) offers `mean_network` for separate lists of bounded scores. For a fixed circle, `circular_sites` assigns columns cyclically to split coordinates. With `logarithmic=True`, successive pairs of independent columns give agreement products. Query this interval in the coordinate `1 - exp(-2 * weight / c)` on [0,1), where the distance is minus `c` times the log of the agreement probability. The zero-weight query uses 0 in either convention. Membership of a rational candidate uses random bits as needed. Finite precision endpoints are enclosed by inner and outer bands.

For the single-change example, `single_change_sites(columns)` returns an interval for every bipartition, indexed by the side excluding taxon zero. Query a length divided by the known upper bound on total tree length. Every site has at most one change, and an edge is selected with probability equal to its scaled length. The family is exponential and can leave many splits without trials.

[intervals.py](code/intervals.py) provides `confidence_intervals` with fixed positive scales, `grouped_intervals` with a denominator block length `r` and `confidence_network` for replicate distance matrices. Supply `precisions` for unequal row precision. A lower endpoint above the upper endpoint indicates an empty interval.
