# Exact tariff sensitivity for resource-budgeted routes

This package answers `shibuya1997.4` by combining Shibuya and Imai's upper-bounded A*, Eppstein-based suboptimal enumeration, and one-parameter analysis for a non-alignment optimization problem. The algorithm returns every feasible route within a fixed tolerance of optimal at any tariff in an interval, with the exact interval on which each route qualifies.

- [Draft paper](docs/paper.pdf) and [TeX source](docs/paper.tex).
- [Source audit](docs/sources.md) and [credits](docs/CREDITS.md).
- [Exact Python tool](scripts/budgeted_routes.py) and [exhaustive checker](checks/verify.py).
- [Draft Lean targets](lean/BudgetedRoutes/Core.lean) and [standalone Palomar archive](palomar-source.zip).

## Example

Use Python 3.10 or later. Save the following JSON as `network.json`. Each road lists its endpoints, positive integer resource consumption, time, and charge coefficient. Road indices count from zero. A route ends on first arrival at the destination. Visits to a location can repeat when the budget permits.

```json
{
  "source":"S",
  "target":"T",
  "budget":4,
  "roads":[
    ["S","T",4,2,4],
    ["S","A",1,5,0],
    ["A","T",2,5,0],
    ["S","T",3,6,2],
    ["S","T",3,7,2],
    ["S","T",5,0,0],
    ["A","A",1,0,0]
  ]
}
```

```sh
python scripts/budgeted_routes.py network.json --interval 0 4 --epsilon 2
python scripts/budgeted_routes.py network.json --tariff 2 --epsilon 2
python checks/verify.py
```

The interval query returns all qualifying routes, exact closed intervals, and the envelope lines between tariff checkpoints 0, 2 and 4. Road 4 is never optimal. It qualifies within tolerance two at tariffs from `3/2` through `5/2`. The point query lists qualifying routes in nondecreasing generalized cost.

All costs use exact rationals. An optional `multipliers` list chooses nonnegative Lagrangian coefficients for the A* bound. The algorithm always includes zero. The paper gives worst-case graph and implicit enumeration bounds. The Python tool uses the explicit sidetrack heap and may scan a tree suffix per result. The state count is pseudopolynomial in the resource budget.

## Lean and Palomar

Nine Lean proofs remain unfinished. The toolchain and Mathlib dependencies are pinned. The Palomar archive includes both draft modules, Comparator configuration and metadata, the manuscript, Python files and a SHA-256 manifest. Lean compilation and Comparator were deferred.
