# Cost-optimal ECToBlob levels

[ECToBlob's level-choice question](../../../questions/ectoblob.3.json) asks how to set the T1 and star thresholds as sample size grows. This package minimizes a specified finite calibration risk with asymmetric costs for retaining a false edge and contracting a true one. The exact solution allows closed threshold bands and finds a nonincreasing schedule jointly over sample sizes. For geometrically weighted sample sizes, an optimal finite prefix gives an explicit bound on excess risk for the infinite schedule. The empirical version uses the same simulated records to construct breakpoints and fit the schedule, with an excess-risk bound against the population optimum. A quartet minimax result explains why arbitrary short branches preclude uniform consistency.

* [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
* [Source and test conventions](docs/RESEARCH.md) and [proof map](docs/FORMALIZATION.md)
* [Level optimizer](src/levels.py), [exact replay](checks/verify.py), [simulation example](checks/empirical.py) and [R selector replay](checks/replay_selector.R)
* [Lean project](lean/README.md) and [local verification artifacts](SUBMISSION.md)

## Calibrating thresholds

Give `optimal_schedule` batches in increasing order of sample size. A `Scenario` supplies combined star scores per candidate split, the reference subset of true splits, a path callback, probability mass and nonnegative costs. At a fixed survivor set the callback returns the post-star contraction path. Each step contains the retained splits and its combined tree T1 score. The terminal tree is empty with score one. Fix the combination method, tie behavior and any test randomness inside each scenario. Use integers or `Fraction` throughout for exact comparisons.

```python
from sys import path
path.insert(0, "src")
from fractions import Fraction as Q
from levels import Batch, Scenario, Step, optimal_schedule

edge = frozenset({"a|b"})
empty = frozenset()
def trace(active):
    last = Step(empty, Q(1))
    return (Step(edge, Q(1, 4)), last) if active else (last,)

s = Scenario((("a|b", Q(1, 2)),), edge, trace, Q(1), Q(1), Q(5))
band = (Q(1, 100), Q(99, 100))
fit = optimal_schedule([Batch((s,), band, band)], rule="early")
assert fit.risk == 0
```

The returned pairs have coordinate order (alpha, beta). Equality at the star threshold retains the edge. Equality at the T1 threshold is a non-rejection. The paper's selectors start after star contraction. For an MSCquartets 3.3 trace converted to `Step` values, `source_trace_from_release` discards the pre-star row. The [source crosswalk](docs/RESEARCH.md) describes the difference at exact ties.

For simulated data, `empirical_schedule` takes equally weighted, independent records with one scenario per stage and the same record ordering across stages. Supply caps on the number of candidate edges and per-edge cost that hold for the entire population, together with the desired failure probability. The fit uses the exact optimizer. The radius uses floating-point arithmetic. The guarantee compares risk under the calibration law, so transfer to other networks needs a separate justification. The paper gives bands for extending a calibrated schedule to a vanishing sequence under explicit test assumptions.

## Infinite schedules

With nonincreasing positive lower endpoints and upper endpoints tending to zero, extend the optimized prefix by later lower endpoints. For a uniform loss cap $L$ and geometric weights $(1-r)r^{h-1}$ the infinite optimum lies between the fitted prefix risk and that risk plus $Lr^N$ after stage $N$. Supply unit-weight batches and exact rational inputs. The cap must hold for future stages too.

```python
from levels import geometric_schedule

prefix, tail = geometric_schedule([Batch((s,), band, band)], Q(1, 2), 5)
assert prefix.risk == 0
assert tail == Q(5, 2)
```

## Reproduction

```sh
python -B checks/verify.py
python -B checks/empirical.py
cd lean
lake build
lake env lean scripts/Audit.lean
```

Python uses only the standard library. The source replay is optional and requires the pinned R source, as described in [RESEARCH.md](docs/RESEARCH.md).
