# Intersections of phylogenetic network models with unit transition eigenvalues

The answer to `brits2026.7` describes the intersection of two JC, K2P or K3P network models when nontrivial transition eigenvalues can equal one. It works with either open or closed inheritance probabilities. A signal is additional if it lies in both boundary models and lacks a strict-transition explanation in at least one of them.

For fixed internal block parameters, compare the Walsh coefficients of the log Fourier tables on the blocks. A coefficient on a taxon labeling is the sum of the contributions of blocks that can produce that labeling. An independent edge can change only coefficients supported on its split. This gives a local compatibility test, eliminates the free spectra from feasibility and parametrizes all common signals by independent choices on the free splits. The model description takes the union over admissible block parameters.

For continuous-time channels allowing unit eigenvalues, every nonempty intersection at fixed cores has a greatest Fourier signal. Each other signal is obtained by multiplying with a unique array of common channels on the shared free sides. Outside continuous time the greatest signal can fail to exist for K3P. The exact obstruction is a shared ratio for which neither direction gives a stochastic channel.

The level-one cycle test recognizes a tree signal directly from the edge data. A Kimura five-sunlet can give a tree signal outside both displayed trees. Conflicting cherry resolutions next to an active triangle give an entire additional intersection containing non-tree signals.

- [Paper](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source conventions and scope](docs/RESEARCH.md)
- [Proof map](docs/FORMALIZATION.md) and [verification](VERIFICATION.md)
- [Switch-table calculations](src/intersections.py) and [cycle reduction](src/boundary_trees.py)
- [Lean project](lean/README.md) and [local package instructions](SUBMISSION.md)
- [Lean source archive](BoundaryTrees-source.tar.gz) and [package archive](submission.zip)

## Executable checks

Run `python -B checks/verify.py` with Python 3.10 or newer. The exact checks use the standard library and include ordinary-state distributions for the examples.

For a fixed-core example, run from the package root.

```python
import sys
from fractions import Fraction as Q
sys.path.insert(0, "src")
from intersections import Block, Law, Model, intersect

half = (Q(1), Q(1, 2), Q(1, 2), Q(1, 2))
triangle = Block(3, (0, 0, 0, 1, 2), (Q(1, 2),), (half, half, half),
                 ((0, 3, 1), (3, 0, 2)))
base = frozenset({1, 2, 4, 8, 15, 7})
left = Model(5, base | {3}, (triangle,))
right = Model(5, base | {5}, (triangle,))
match = intersect(left, right, Law("JC"))
assert match.left[3] == match.right[5] == (1, 1, 1, 1)
assert intersect(left, right, Law("JC", strict=True)) is None
```

A set of taxa or ports is a bit mask. Bits start at zero. Each switch row lists port masks in original edge order, using zero for a deleted edge. The true bit for event `i` has probability `probs[i]` and rows are indexed by the integer switch word. For a graph, use the side excluding the anchor port. The example has anchor 4 and uses port 2 for the hybrid group.

`intersect` takes models with specified internal weights and spectra. It returns `None` if these cores cannot meet, and otherwise supplies the correction ratios and one pair of compatible free arrays. Output spectra are represented by their `degree` powers. `Signature.target` accepts a positive normalized stored Fourier table with two bits per taxon, least significant taxon first. `Model.explain` computes the forced free channels at fixed core parameters. `Signature.tree` returns the supported tree spectra or rejects the signal. `greatest_ctmc` returns the arrays giving the greatest common signal under a continuous-time boundary law, or `None` if there is no match. `greatest_pair` takes an unpowered rational split ratio and a boundary law. It returns the degree and powered spectra of the greatest pair, or `None` if no greatest pair exists. Unknown core parameters are governed by the paper's finite semialgebraic conditions. The Python routines take exact rational inputs and do not run quantifier elimination.

`reduce_boundaries` takes ordered undirected edge keys, a taxon set and the cycle decomposition of a binary level-one input. It uses the values in `fractions.Fraction` directly, returns rational squares of the effective spectra and raises `TreeObstruction` if no admissible tree exists. `split_spectra` lists nonidentity splits excluding the least leaf. The caller supplies a valid decomposition.
