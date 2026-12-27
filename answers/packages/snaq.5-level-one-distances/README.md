# Root placement and outgroup-free edge support on phylogenetic networks

[Solís-Lemus and Ané](https://doi.org/10.1371/journal.pgen.1005896) ask how to compare networks without an outgroup and how to measure the effect of local changes on rooted distances. The [paper](docs/paper.pdf) treats labelled networks of arbitrary level, allowing parallel edges and loops.

**Network distance** uses one alignment of all internal vertices. Subtract the largest possible number of shared edge occurrences from the larger edge count. Forgetting directions can only decrease this metric. On rooted inputs, take the projected distance in batches of a fixed positive size and charge at least one for distinct rooted topologies. Distinct rootings of one projection cost one. With batch size two, the terminal interchange on a caterpillar with `n ≥ 4` leaves costs one while Nakhleh's rooted distance is `n − 1`.

**Edge support** uses separate local comparisons. Match edges with the same taxon sets after a cut and isomorphic neighbourhoods around their distinguished links. For a key with `a` reference occurrences and `b` sample occurrences, each reference copy gets `min(a,b)/a`. Average these shares over weighted bootstrap samples. Their sum is the average maximum matching size. Increasing the radius can only decrease this total. Individual scores can go either way.

## Example

With Python 3.10 or later, compare samples that differ by one copy of an arrow.

```python
from fractions import Fraction
from edge_support import Network
from mixed import bootstrap, distance, match_edges

def graph(copies):
    arrows = ((1, 3),) * copies + ((2, 3),)
    edges = ((1, 4), (2, 5), (3, 6), (1, 2)) + arrows
    return Network(edges, {4: "A", 5: "B", 6: "C"}, arrows)

ref, sample = graph(2), graph(1)
assert distance(ref, sample) == 1
assert not match_edges(ref, sample, radius=None)
scores = bootstrap(ref, [(sample, 3), (ref, 1)], radius=None, simple=True)
assert scores[4] == scores[5] == Fraction(5, 8)
assert sum(scores) == Fraction(25, 4)
```

At full radius the graphs differ in multiplicity. With `simple=True`, the neighbourhood keeps a single occurrence per typed link. Matching still uses the input copies. Each parallel reference arrow gets half credit against the sample and full credit against the reference.

## Inputs and choices

* [mixed.py](mixed.py) takes `Network(edges, taxa, hybrid_arcs)`. Use integer vertex names, map the sampled vertices to distinct taxon strings and list each edge occurrence. For each unordered endpoint pair, the supplied arcs orient the first corresponding occurrences in order. Use a common taxon set. Set `semidirected=False` for unsigned comparisons.
* `align` returns the distance, vertex pairs and matched zero-based edge indices. `distance` accepts a positive integer `budget` with default one. `contexts`, `match_edges` and `bootstrap` use radius one and retain multiplicities by default. Set `radius=None` for the entire connected component. Exact alignment and neighbourhood comparisons can take factorial time.
* [rooted.py](rooted.py) takes a `Rooted(arcs, taxa)` acyclic network with a crown and no stem. `project()` suppresses a binary crown and keeps arrows into hybrids. `rooted_distance` defaults to a budget of two. `mark` and `recover` give the marker representation. The cut-edge transfer metric in the paper is a separate theoretical construction.
* [edge_support.py](edge_support.py) provides a strict rule for simple level-one graphs using bridge splits, cycle order and hybrid position. The [examples](checks/graphs.py) illustrate the general neighbourhood rule on intersecting cycles.

## Proofs and checks

[TeX](docs/paper.tex) · [Formalization map](docs/FORMALIZATION.md) · [Theorem table](docs/theorem-map.tsv) · [Scope report](docs/REPORT.md) · [Lean](LEAN.md) · [Verification guide](docs/VERIFICATION.md) · [Credits](docs/CREDITS.md)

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

The [standalone archive](palomar-source.zip) includes the [Comparator configuration](lean/palomar/RootedEdgeSupport/comparator.json) and [metadata](lean/palomar/RootedEdgeSupport/formalization.yaml).
