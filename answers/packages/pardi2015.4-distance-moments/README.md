# Distance moments and Bayesian inference for weighted phylogenetic networks

[Pardi and Scornavacca](https://doi.org/10.1371/journal.pcbi.1004135) ask how to use edge lengths for distance and Bayesian inference on networks. Here each locus supplies the joint leaf distances of one random display. All pairs share the same parental choices. The lengths can measure evolutionary divergence without a clock.

**Reconstruction from distance moments.** For a positive binary network with vertex-disjoint cycles of length at least four, independent interior switches and labelled tips, the scan recovers the complete law of displayed distances. It works at balanced inheritance. The recovered response rows identify the hybrid and order each cycle's attachment groups. A correction to the mean gives the bridge tree, so the labelled graph and incoming-edge probabilities can be recovered without a supplied skeleton. Exactly one transfer per hybrid remains free. A transfer subtracts a common amount from its incoming lengths and adds it to the incident bridge, subject to positivity.

The moment correction permits independent centered additive noise with known projected moments through order four and known cross-covariances. The paper gives decision margins and convergence conditions. Average distances alone can lose information used here.

**Fitting a finite list.** Each candidate supplies its own topology, edge lengths and inheritance probabilities. Under a common contamination model, exact codes for the joint distance matrices preserve differences between display laws. Squared loss gives a distance fit to empirical report frequencies. The Bayesian fit gives posterior probabilities on the candidate list. An explicit finite-sample bound controls empirical score reversals, and the expected posterior of a distinguishable rival decays exponentially. Equal laws preserve prior odds. These comparisons can use more general finite path tables.

The data model omits within-display coalescence and unknown rate multipliers. The reconstruction gives an unrooted graph with designated hybrids. It makes no claim about root placement.

## Exact example

Run the following from the package root with Python 3.10 or later. A switch `(i, j, p)` keeps edge `j` with probability `p` and edge `i` otherwise. The incoming edges occupy the indicated positions in the edge list.

```python
from fractions import Fraction as F
from src.distance_moments import compare, displays, reconstruct

labels = ["a", "b", "c", "d"]
edges = [(0, 1, 2), (0, 3, 3), (1, 2, 1), (2, 3, 4)]
edges.extend((i, leaf, 1) for i, leaf in enumerate(labels))
truth = displays(labels, edges, [(0, 1, F(1, 2))])
rival = displays(labels, edges, [(0, 2, F(1, 2))])
recovered = reconstruct(labels, truth)
assert displays(labels, *recovered) == truth
data = list(truth) * 3
scores, post = compare([truth, rival], data, [1, 1])
assert scores[0] < scores[1] and post[0] > post[1]
```

[The Python implementation](src/distance_moments.py) uses rational arithmetic. Its population reconstruction expects exact inputs, including an optional centered finite error law. The two candidate scores use individual reports and the same background distribution. The default background is uniform on the union of the candidate supports. A supplied positive background can include additional observations.

## Paper and formalization

[Manuscript](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Theorem alignment](docs/theorem-map.tsv) · [Reproduction instructions](VERIFICATION.md)

The [Lean library](lean/DistanceMoments.lean) includes a direct graph proof from paths, cuts and leaf medians. The [Challenge](lean/palomar/DistanceMoments/Challenge.lean) and [Solution](lean/palomar/DistanceMoments/Solution.lean) use [shared definitions](lean/DistanceMoments/Common.lean). The [Comparator configuration](lean/palomar/DistanceMoments/comparator.json) and [formalization metadata](lean/palomar/DistanceMoments/formalization.yaml) specify the targets.

## Attribution

Fabio Pardi and Céline Scornavacca proposed the research direction. The-Anh Vu-Le directed the investigation. OpenAI Codex assisted with the proofs, manuscript, formalization and tests.
