# Cherry-picking covers of explicitly listed phylogenetic subnetworks

For [kollmann2026.6](https://github.com/vltanh/phylogenetics-open-questions/blob/main/questions/kollmann2026.6.json), the general explicit-list problem is NP-complete. Each fixed budget of at least three is NP-complete even for a normal binary reference with one reticulation. The targets can all be ordinary three-leaf trees or all be normal five-leaf networks retaining that reticulation. The certificate bound allows references and targets of arbitrary degree.

On binary trees the minimum equals the chromatic number of a graph of conflicting choices of child survivors. Budgets one and two admit polynomial tests and witness reconstruction. Ordinary pairs admit a polynomial matching algorithm for arbitrary budgets. Requiring agreement on the final surviving label gives APX-completeness on pairs with a variable budget. The [exact algorithm](src/pairs.py) for mixed pairs takes $2^{O(k)}$ time times a polynomial in the input size, where $k$ bounds the number of rows. The [fractional loss algorithm](src/round_pairs.py) gives a polynomial factor-two approximation.

The list of requested targets is an input. These reductions do not determine the complexity of an implicit family such as all orchard subnetworks.

## Manuscript and proofs

* [Paper](docs/paper.pdf) and [TeX](docs/paper.tex)
* [Source conventions and related results](SOURCE_AUDIT.md)
* [Lean definitions](lean/ExplicitCover/Defs.lean) and [proof map](docs/FORMALIZATION.md)
* [Challenge](lean/palomar/ExplicitCover/Challenge.lean), [Solution](lean/palomar/ExplicitCover/Solution.lean), [Comparator targets](lean/palomar/ExplicitCover/comparator.json) and [metadata](lean/palomar/ExplicitCover/formalization.yaml)
* [Verification commands](VERIFICATION.md), [standalone sources](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)

The Lean statements give exact feasibility equivalences, subnetwork witnesses, certificate bounds and correctness of the network decision procedure. The paper supplies the running times and the transfer from published NP-completeness theorems.

## Using the algorithms

In [color_cover.py](src/color_cover.py) a pair of child subtrees denotes a binary fork. Each leaf has a distinct hashable label other than a tuple. The following example, run with `src` on the Python import path, reconstructs a cover for crossing pairs with opposite requirements inside a cherry.

```python
from color_cover import BinaryTree, minimum_coloring, portfolio
from pairs import ordinary_pairs, mixed_pairs

tree = BinaryTree(((1, 2), 0))
targets = [(1, 0), (2, 0)]
profiles = [tree.requirements(a) for a in targets]
rows = portfolio(tree, profiles, minimum_coloring(profiles))
assert len(rows) == 2
assert ordinary_pairs(tree, targets, 1) is None
assert len(ordinary_pairs(tree, targets, 2)) == 2
assert len(mixed_pairs(tree, [(a, True) for a in targets], 2)) == 2
```

`two_colors` runs the sparse bipartiteness test. `minimum_coloring` uses exact search beyond that case. `graph_instance` builds the comb or perfect reference. `triple_instance` and `survival_instance` implement the reductions from coloring and vertex cover. The [pair algorithms](src/pairs.py) accept singleton requests as well. `mixed_pairs` stores the multiplicities of boundary winners and their survival marks. `winner_vectors` implements the full winner table. With SciPy installed, `round_pairs.twice` returns an integer lower bound and a cover. A numerical proposal that fails the matching test raises `ArithmeticError`. See [verification](VERIFICATION.md) for the arithmetic certificate.

In [network.py](src/network.py), a `Network` has a string root and a frozen set of directed arcs between strings. The target list consists of `(target, survival)` entries. `minimum` returns a shortest cover or `None` for infeasibility. `verify` checks a supplied bounded certificate. Set `tree_child=True` for TCS rows. The routines validate graph degrees and label inclusion and assume that the targets are subnetworks. Exact enumeration is intended for small instances.

```python
from network import diamond, minimum, verify

reference = diamond()
requests = [(reference, True)]
rows = minimum(reference, requests, tree_child=True)
assert verify(reference, requests, rows, 1, tree_child=True)
```
