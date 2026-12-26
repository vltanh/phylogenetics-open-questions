# Exact Colijn–Plazzotta moments

The [manuscript](docs/paper.pdf) gives exact means and variances of the Colijn–Plazzotta rank under Yule and uniform labelled-tree (PDA) sampling. Its cumulative-moment algorithm enumerates shapes through half the target leaf count. The manuscript also identifies the third-largest rank and derives the next asymptotic terms for both models. [TeX source](docs/paper.tex)

From the package directory, run the following to compute the exact mean and variance for five leaves. Use `Yule` in place of `PDA` for the Yule law.

```bash
PYTHONPATH=algorithm python3 -c 'from moments import collect; print(collect(5, "PDA"))'
# (Fraction(68, 7), Fraction(360, 49))
```

The [Lean project](lean/) verifies the finite sweep and normalization identities, rank bounds by height, explicit witnesses for the three candidate ranks, the conditional moment remainder bound, and the exact variance identity. The manuscript gives the global extremal ordering, sampling probability ratios, asymptotic limits, and arithmetic operation bound. Build the Lean project with `cd lean && lake build`. The [Palomar configuration](lean/palomar/CPMoments/comparator.json) lists the compared statements.
