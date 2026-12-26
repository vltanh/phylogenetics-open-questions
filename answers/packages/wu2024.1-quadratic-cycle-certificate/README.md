# Quartet invariants for hybridization cycles with repeated samples

[Question](../../../questions/wu2024.1.json) · [Paper](docs/paper.pdf) · [Source](docs/paper.tex) · [Lean correspondence](docs/COVERAGE.md)

For an ordered cycle of any size at least five with fixed attached trees, first-merger probabilities and independent parental choices produce a rational coefficient matrix. Its nullspace generates every polynomial CF invariant through a chosen degree. With two hybrid descendants, mixed differences identify their shared survival probability away from zero denominators and give invariants of degree at most four. With one sample per vertex, the exact stochastic image has a quadratic certificate including collapsed edges.

## Repeated sampling

Use the Python interface from this directory. Supply the hybrid block first, then the other blocks in cyclic order. Each block is a unique leaf label or a rooted binary tuple of subtrees. The example has a pair of hybrid descendants.

```python
from src.cycle_certificate import quartet_polynomials, invariant_basis
blocks = (("h", "H"), "a", "b", "c", "d")
coordinates = quartet_polynomials(blocks)
for equation in invariant_basis(coordinates, 2):
    print(equation)
```

Each coordinate key gives the quartet in traversal order and a split index. Indices 0, 1 and 2 pair the first taxon with the second, third and fourth respectively. A relation maps tuples of coordinate keys to rational coefficients. The empty tuple is the constant term. Parameter monomials use `g` for inheritance, `u,v` for incoming survivals, `z0,z1,...` for the path and `s0,s1,...` for block stems. A suffix `L` or `R` descends into a block. The basis can grow rapidly with the degree and input size.

For a fixed hybrid pair, `paired_contrasts(table, mismatches)` uses a singleton table and three times either cross-split probability for each pair of distinct path vertices. It yields the tuple, mixed difference and observable product. A nonzero product gives the shared survival as their ratio.

## Singleton certificate

```sh
python src/cycle_certificate.py checks/example_8_cycle.json
```

The JSON supplies `cycle_order` with the hybrid first, then one CF row per quartet in that order. Supply triples for `ab|cd`, `ac|bd` and `ad|bc` as integers or rational strings. A valid anchored table gives a unique rational inverse. When the interior collapses, the inheritance parameter ranges over the open interval `(a,1-b)` and the checker returns its midpoint as a witness.

## Verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

Install `checks/requirements.txt` and run the checks from this directory.

```sh
python checks/verify.py
python checks/source_check.py
python checks/package.py --verify
(cd lean && lake build && lake env lean scripts/Audit.lean)
```

See the [review](REVIEW.md), [sources](docs/LITERATURE.md) and [local comparison instructions](SUBMISSION.md).
