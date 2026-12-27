# Shared quartet evaluation and distinguishable candidate search beyond level one

[Solís-Lemus and Ané](https://doi.org/10.1371/journal.pgen.1005896) ask how to use quartet pseudolikelihood on networks with intersecting cycles. A candidate predicts a set of quartet probability tables, with every row using the same metric network. **Two compact sets give the same optimized score on every count table exactly when the sets coincide.** Even tests built from shared gene trees suffice when the candidates admit joint laws for those observations.

The search groups candidates with identical images and returns every compatible label at each fitted table. An intersection can preserve genuine ambiguity. If the population table belongs to the panel, supported empirical frequencies converging to it eventually exclude every label missing that table.

## Models and search

[quartets.py](quartets.py) evaluates quartet concordance factors (CFs) on a rooted acyclic network of arbitrary level with at most two parents per vertex. It supports independent and common inheritance under the network multispecies coalescent. With zero survival, distinct sampled tips on binary networks give the displayed-tree law. The shared table has at most v⁴ states for v vertices. The arithmetic cost is O(v⁴) plus output work.

[topologies.py](topologies.py) enumerates simple rooted binary networks with labelled tips up to a supplied hybrid bound. [search.py](search.py) accepts continuous rational boxes, replays score certificates and checks image disjointness. Its tolerance bounds the score error. Some ties can remain unresolved. The general exact decision argument uses real quantifier elimination in the [paper](docs/paper.pdf).

## Example

With Python 3.10 or later, fit an equal-weight, equal-survival grid to counts in resolution order 12|34, 13|24, 14|23.

```python
from fractions import Fraction as F
from quartets import Parent, QuartetOracle, grid_search
from topologies import panel

def points():
    for shape in panel(4, 2):
        parents = tuple(tuple(Parent(i, F(1, 2), F(1, len(row))) for i in row)
                        for row in shape)
        tips = range(len(shape) - 4, len(shape))
        yield shape, QuartetOracle(parents).table(tips)

fit = grid_search(points(), {(0, 1, 2, 3): (4, 1, 1)})
assert fit.value == F(4, 729)
assert len(fit.winners) > 1
```

The keys of `fit.fitted_signatures` are optimal tables and the values are their sets of labels. The image classes refer to the supplied grid. For continuous fitting, see the [intersecting-cycle example](checks/panel.py) with variable inheritance and survival.

## Proofs and checks

[TeX](docs/paper.tex) · [Formalization map](docs/FORMALIZATION.md) · [Scope report](docs/REPORT.md) · [Lean](LEAN.md) · [Verification guide](docs/VERIFICATION.md) · [Credits](docs/CREDITS.md)

Run from the package root. The Python example checks use the standard library. The catalogue check uses PyYAML and jsonschema.

```sh
python3 -B checks/verify.py | diff -u checks/example.json -
python3 -B checks/catalogue.py
cd lean
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
cd ..
python3 -B checks/comparator.py
python3 -B checks/package.py
```

The [standalone archive](palomar-source.zip) includes the [Comparator configuration](lean/palomar/CoupledQuartets/comparator.json) and [metadata](lean/palomar/CoupledQuartets/formalization.yaml). The [Julia check](checks/pinned_qgof.jl) compares the examples to a pinned external evaluator.
