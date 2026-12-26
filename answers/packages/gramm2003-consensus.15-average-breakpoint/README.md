# Signed breakpoint medians at average distance

For a nonempty list of signed linear orderings of the same distinct genes with fixed endpoint markers, the solver returns an optimal signed ordering when its total breakpoint distance is within the supplied budget. For \(k\) inputs and total budget \(d\), the running time is \(2^{10\lceil d/k\rceil}\operatorname{poly}(n,k)\), with ordinary input-processing cost for the budget. [Proof](docs/paper.pdf) · [Gramm's question](https://d-nb.info/973911271/34#page=145)

Use positive and negative integers for the two orientations of each gene. The return value is a distance and a signed witness, or `None` when no ordering meets the budget.

```python
from checks.median import solve

assert solve([(1, 2), (1, 2), (1, -2)], 2) == (2, (1, 2))
```

Run `python checks/verify.py` to compare the solver with exhaustive signed-order optimization and with certified proper-cycle families. Lean verifies the frequency budgets, the numerical exchange inequality, the subset-table bound, and the dispersion inequalities. The manuscript proves the tour exchange, the dynamic program, and witness recovery. [Verification scope](docs/REPORT.md) · [Source archive](palomar-source.zip)
