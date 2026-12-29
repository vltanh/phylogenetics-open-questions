# Information in induced subnetworks and the minimum level of a joint display

[Question](../../../questions/vaniersel2017.6.json) · [Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Lean statements](lean/palomar/ArityThreshold/Solution.lean)

[Van Iersel et al., Section 8](https://doi.org/10.1007/s11538-017-0275-4) ask whether the level-one transfer theorem holds for trinets and what extra information larger induced networks provide. All restrictions retain the original leaf labels and all paths below the lowest stable ancestor.

## Information in a complete deck

An internal vertex survives whenever a suitable pair of leaves is selected. With n total labels, each internal vertex therefore appears on at least binomial(n−2,k−2) cards of a complete k-deck. This gives an explicit order bound for enumerating every recoverable source, even with unrestricted degrees. The possible values of an invariant form a finite set. It is newly determined exactly when that set becomes a singleton on the finer class but varies across the coarser class.

[Source search](checks/visibility.py) compares labelled graphs up to isomorphism. Its `fibre` function accepts a set of label names and a dictionary from observed subsets to reduced graphs. The subsets must cover every pair. The search is exhaustive and intended for small examples.

## Minimum display level

Two observations on overlapping triples can require level two. For matching ordered pairs the frequencies at levels zero, one and two are 9, 417 and 6. The exceptions have distinct gall paths around their common fork. A single construction minimizes both level and total reticulation count. More generally, for level-one extensions on m common labels and one private label each, the sharp maximum minimum level is 2m²−m−3. Even with fixed arity k ≥ 3, selected level-one observations can force level n−O(√n).

[Assembly](checks/assembly.py) constructs simultaneous witnesses. [Graph tests](checks/joint.py) compare extension codes with fork and gall enumeration and compute the actual levels by biconnected decomposition. [Trinet tests](checks/verify.py) check the exceptional pairs and explicit witnesses. The enumeration uses the [trinet package](https://github.com/vltanh/phylogenetics-open-questions/pull/599). The graph representation follows the [binet package](https://github.com/vltanh/phylogenetics-open-questions/pull/688).

## Formal scope

Lean proves vertex visibility, the weighted and complete bounds, finite source equality and invariant tests for numbered graphs with labelled observations. The effective enumeration and nesting argument are in the manuscript. Lean proves the block and marked reticulation bounds, code histogram, connectivity test and arithmetic estimate. The optimum and pair reductions assume the forcing and construction data established in the paper. The graph classification, unconditional obstruction and graph counts in GraphGoals are proposition definitions.

[Definitions](lean/ArityThreshold/Defs.lean) · [Proof map](lean/README.md) · [Comparator](lean/palomar/ArityThreshold/comparator.json)

## Reproduction

Use Python 3.10 or later with assertions enabled. Run from the package directory.

```sh
python3 -B checks/visibility.py
python3 -B checks/verify.py
python3 -B checks/joint.py
python3 -B checks/package.py --check
cd lean
lake build
lake env lean scripts/Audit.lean
```
