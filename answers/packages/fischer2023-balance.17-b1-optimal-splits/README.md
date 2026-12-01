# A binary-digit rule for counting all B₁-maximizing trees

This package completes the count in fischer2023-balance.17. The Fischer–Hamann–Wicke characterization records the optimum height histogram and value. The new root split rule propagates a carry through the low binary digits of the child sizes and determines every multiplicity, for both arbitrary and binary shapes.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Scope, primary sources and checks](docs/REPORT.md)
- [Exact counting routine](checks/count.py) and [checks](checks/verify.py)
- [Lean statements](lean/B1Count/Main.lean) and [Palomar source](lean/palomar/B1Count/formalization.yaml)

Run `python3 checks/verify.py`. The eight implementation proofs are unfinished. Lean compilation was deferred.
