# Exact tariff sensitivity for resource-budgeted routes

The [manuscript](docs/paper.pdf) addresses the transfer beyond alignment
posed by Shibuya and Imai in Section 5. The algorithm returns every
resource-feasible route whose cost lies within a specified additive
tolerance at some tariff in a compact interval. Each output includes its
entire qualifying tariff interval. A fixed-tariff query yields qualifying
routes in nondecreasing cost.

- [Manuscript source](docs/paper.tex) and [source notes](docs/sources.md)
- [Exact Python tool](scripts/budgeted_routes.py), [exhaustive checker](checks/verify.py)
  and [boundary cases](checks/oracle.py)
- [Lean and Comparator scope](LEAN.md)
- [Standalone archive](palomar-source.zip) and [SHA-256](palomar-source.zip.sha256)

Run from the package with Python 3.10 or later.

```sh
python3 -B scripts/budgeted_routes.py checks/network.json --interval 0 4 --epsilon 2
python3 -B scripts/budgeted_routes.py checks/network.json --tariff 2 --epsilon 2
python3 -B checks/verify.py
python3 -B checks/oracle.py
```

Each road gives its endpoints, positive integer resource use, nonnegative
travel time and nonnegative toll coefficient. Road indices are zero-based
and distinguish parallel roads. A route stops on its first arrival at the
destination. A location can recur when the remaining resource allows it.
Tariffs, tolerances and costs use exact rationals. An optional
`multipliers` list selects nonnegative Lagrangian coefficients, with zero
always included.

The [fixture](checks/network.json) contains a route that is never optimal
and qualifies from `3/2` through `5/2` at tolerance two. The Python ranking
implementation uses an explicit sidetrack heap and can scan a tree suffix
for each output. Budget lifting and fixed-query preparation are
pseudopolynomial in the resource budget. Sweep costs also depend on the
envelope and output.
