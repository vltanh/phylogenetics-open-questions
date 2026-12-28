# Precision limits for gene-tree likelihoods under the network coalescent

[Wen, Yu and Nakhleh](https://doi.org/10.1371/journal.pgen.1006006) ask for efficient likelihood estimation with guarantees. Here the data consist of rooted gene-tree topologies at independent loci. Each leaf contributes a lineage. At a reticulation, every arriving lineage chooses its own parent with the specified locus-specific probabilities.

[The sampler](likelihood.py) estimates the likelihood product in their Equation (3). A topology indicator gives a factor of that product. Any polynomial-time rational score between zero and one can replace the indicator, including a normalized table of weights on alternative gene trees. The bit algorithm takes rational nonnegative durations and inheritance probabilities, including endpoints.

* `estimate` returns a rational number within additive tolerance $\varepsilon$ of the product except with probability $\delta$. Its running time is polynomial in the input size, $1/\varepsilon$ and $\log(1/\delta)$.
* `relative` needs a positive lower bound $p_*$ on each factor. It achieves relative error $z$ with the same confidence in time polynomial in the input size, $1/z$, $1/p_*$ and $\log(1/\delta)$. The product itself can be exponentially small.

The guarantees assume independent fair random bits. A complete switching count is recoverable at absolute precision $2^{-r-3}$ on a calendar constructed from the graph. Even a uniform quarter-relative guarantee at that calendar would decide the [NP-complete tree display problem](https://doi.org/10.1007/s00285-016-0993-5). The construction uses fair inheritance and positive integer durations. It explains why direct simulation can be useful at one precision and prohibitively expensive at another. Additive accuracy can be uninformative about likelihood ratios near zero.

## Example

Run from the package root with Python 3.10 or later. Index the vertices from younger to older. Each parent list puts the parent selected with the supplied inheritance probability first. The terminal vertex is the root. The example scores the target tree with cherry `AB` at a locus.

```python
from fractions import Fraction as Q
from random import Random
from likelihood import Network, estimate

parents = [(3,), (4,), (5,), (4, 5), (6,), (6,), ()]
lengths = {(v, p): Q(2, 3) for v, above in enumerate(parents) for p in above}
network = Network(parents, dict(enumerate("ABC")), lengths)
target = frozenset(map(frozenset, ["A", "B", "C", "AB", "ABC"]))
score = lambda tree: int(tree == target)
loci = [({3: Q(1, 3)}, score)]
value = estimate(network, loci, Q(1, 10), Q(1, 20), rng=Random(11))
assert 0 <= value <= 1
```

The seed makes this demonstration reproducible. Leave `rng` unspecified to use `SystemRandom`. The topology argument is a frozen set of frozen clades, including singletons and the whole leaf set. Every score must be deterministic. Each locus supplies a map from reticulation index to first-parent probability. Append entries to `loci` to estimate a product.

## Mathematical and executable scope

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Sources](docs/SOURCES.md) · [Proof map](docs/FORMALIZATION.md) · [Checks](VERIFICATION.md)

[Lean](LEAN.md) treats binary networks with independent uniform coordinates. It proves the graph characterization of switch clades, likelihood coupling, precision tests, concentration for whole batches and locus products, Poisson identities and a cutoff inequality. The manuscript gives the bit-cost calculation, the jump-process interpretation, the multifurcation extension and the use of the published complexity theorem. The [executable checks](checks/verify.py) include a separate exact rational finite-state calculation. The result concerns estimation at a fixed network. Search, posterior mixing and densities at exact gene-tree branch lengths are separate problems.

## Attribution

Dingqiao Wen, Yun Yu and Luay Nakhleh posed the question. The-Anh Vu-Le directed the research. OpenAI Codex assisted with the manuscript, proofs, Lean formalization and executable checks.
