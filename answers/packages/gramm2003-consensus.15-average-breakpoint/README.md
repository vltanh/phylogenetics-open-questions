# Breakpoint medians at bounded average distance

For a nonempty list of signed linear orderings of the same genes, the solver finds a minimum-total-distance ordering when the optimum is within the supplied budget. It runs in single-exponential time in the allowed mean distance, even for arbitrarily many input orderings. This answers Gramm's normalized-parameter question, including the average-distance case left open in PR 549. [Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Original question, p. 131](https://d-nb.info/973911271/34) · [Earlier partial result](https://github.com/vltanh/phylogenetics-open-questions/pull/549)

The Python implementation uses only the standard library. Signed integers encode orientation and the two ends of a linear ordering are distinguished. The budget counts total breakpoint distance across the input. The return value is the optimum and a signed witness, or `None` if the optimum exceeds the budget.

```python
from checks.median import solve

print(solve([(1, 2), (1, 2), (1, -2)], 2))
# (2, (1, 2))
```

Run `python3 checks/verify.py` from this directory to reproduce the comparisons with exhaustive optimization and the cycle-family tests. [Solver](checks/median.py) · [Verification record](docs/REPORT.md)

The standalone source includes eight draft Lean targets. Each library proof is unfinished. Compilation is deferred. [Palomar metadata](lean/palomar/AverageBreakpoint/formalization.yaml) · [Credits](docs/CREDITS.md)
