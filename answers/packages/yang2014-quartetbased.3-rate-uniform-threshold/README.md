# A sharp rate-uniform threshold for QuartetSuite

For a Jukes–Cantor quartet with positive pendant lengths paired within each true cherry, (a,a,b,b), a single percentage succeeds at every positive common rate exactly when it is 100/3 and the internal length is at least (a+b)/6. The proof uses the actual minimum of the trivial-split candidates. The same percentage also succeeds for finite nonnegative mixtures of admissible laws on the same split, taking minima after mixing.

The general question for arbitrary pendants, larger networks and other substitution models remains open.

## Evaluate the split weights

    python3 checks/calculator.py --jc-cherries 1/64 729/4096 1/4

The calculator returns the exact quartet weights, trivial weights and the interval of successful percentages. For the example, the true split is 01|23 and its successful interval contains 100/3.

## Manuscript and Lean

[Manuscript](docs/paper.pdf) · [LaTeX source](docs/paper.tex)

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

    cd lean
    lake build

[Rate classification](lean/RateThreshold/BalancedRates.lean) · [Palomar metadata](lean/palomar/RateThreshold/formalization.yaml) · [Standalone archive](submission.zip)

The-Anh Vu-Le directed the research.
