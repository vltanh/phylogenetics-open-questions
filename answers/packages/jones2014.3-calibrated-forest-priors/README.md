# Exactly calibrated expert partition priors on forests

**Status: Partial.** Question [`jones2014.3`](../../../questions/jones2014.3.json), also repeated as
`jones2017.3`, asks for species-delimitation priors encoding taxonomists' expert
knowledge. This package gives an exactly calibrated construction for any number
of individuals when the elicited pairs form a forest. The tree decomposition test covers graphs with cycles. Practical dense inference and integration into STACEY remain open.

## Result

Specify a probability `p[e]` that each elicited pair belongs to the same species.
For a partition `P`, let `A(P)` be the elicited edges whose endpoints are in the
same block. Give it mass

```
product(e in A(P), p[e]) * product(e outside A(P), 1-p[e])
-----------------------------------------------------------------
number of partitions having exactly the same elicited-edge pattern
```

The denominator is essential. This law is normalized and reproduces **every
elicited probability exactly**, including 0 and 1. In fact, its full vector of
elicited equality indicators is independent Bernoulli with the chosen parameters.
Unelicited probabilities are determined by the explicitly chosen uniform
completion rule.

Forests are exactly the graphs on which **every** binary equality pattern is
realizable. A cycle can ask for all but one of its pairs to be equal while the
last is unequal, contradicting transitivity. This does not mean all marginal
assignments on cyclic graphs are impossible.

For a connected elicitation tree, a pattern with `k` unequal edges has `Bell(k)`
completions. The general forest count and a quadratic-size integer recurrence
give exact evaluation and an exact sampler. The sampler draws edge indicators
and then a uniform compatible partition using an integer rank. It needs neither
MCMC nor rejection sampling. The quadratic bound counts arithmetic operations. The integers have nonconstant bit length.

## Cyclic constraints and existing priors

For a tree decomposition of the elicitation graph, assign each bag a distribution on its partitions. Each table must meet its pair constraints. On adjacent bags the entire distribution of the partition of their intersection must agree. These linear conditions are necessary and sufficient. Sampling from the root outward and matching the blocks that meet each intersection realizes the tables. A triangle with all pair probabilities equal to 1/3 shows why matching just the pair marginals fails.

The function `glue(left, right)` combines compatible rational tables. Its inputs are dictionaries keyed by partitions, represented as frozen sets of nonempty disjoint frozen sets. The function `recalibrate(base, pattern, target)` replaces the pattern law of a finite model while preserving its within-pattern weights. For example, states of relative weights 2 and 3 in a pattern assigned probability 1/2 receive probabilities 1/5 and 3/10. The function rejects positive target mass outside the supplied support.

Lean covers forest calibration, contraction, ordered completion counts, sampling probabilities and finite reweighting. The tree decomposition criterion and its sampling proof are in the manuscript. The Python implementation and running time are outside the formalization.

## Literature

The broad request was **partially addressed in the literature**. In his
[2016 technical note](https://indriid.com/2016/2016-04-18-priors-pairs.pdf), Jones
already proposed a prior built from spanning-tree products and explicitly
reported shifts between the elicited and induced pairwise probabilities. We
therefore do not claim the first expert-informed prior.

The graphical Bell counts are classical. See
[Galvin and Thanh (2013)](https://doi.org/10.37236/3170). Forest calibration combines these counts with a uniform distribution on each fiber. See [the literature notes](RESEARCH_NOTES.md).

## Deliverables and verification

- [Paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Lean project](lean/) with a statement-by-statement
  [alignment record](lean/ALIGNMENT.md).
- Palomar Challenge, Solution, comparator configuration and formalization
  metadata under `lean/palomar/`.
- [Exact implementation](checks/forest_prior.py) and
  [independent enumeration checks](checks/verify.py).
- [Palomar submission archive](palomar-submission.zip), accompanied by
  [SHA256SUMS](SHA256SUMS). The project path inside the archive is
  `jones2014.3-calibrated-forest-priors/lean`.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

The exact checks enumerate small forests, every completion rank, and the joint pattern laws. They test reweighting on arbitrary graphs and glue overlapping partition laws, including incompatible separators.

```sh
python3 checks/verify.py
python3 checks/forest_prior.py
python3 lean/scripts/prepare.py
python3 checks/package_submission.py
cd docs
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

After building the final PDF, rerun `python3 checks/package_submission.py` from
the question directory to refresh the deterministic archive and checksums.
The included license makes the source archive self-contained.

To replay the formal checks, run the following commands.

```sh
cd lean
lake exe cache get
lake build ForestPrior Palomar
python3 scripts/audit_axioms.py
lake env lake comparator --config=palomar/ForestPrior/comparator.json
```

The Lean/Mathlib version is pinned to `v4.37.0-rc1`, as specified in the manifest. `lean/SOURCE_CHECK.json` records the source-only checks.

This example uses rational probabilities.

```python
from fractions import Fraction
from checks.forest_prior import ForestPrior

prior = ForestPrior(3, [(0, 1), (1, 2)], [Fraction(1, 2)] * 2)
assert prior.mass((0, 0, 0)) == Fraction(1, 4)
assert prior.mass((0, 1, 0)) == Fraction(1, 8)
partition = prior.sample()
```

The graph is an **elicitation graph on individuals**, not a species tree.
Partitions can have disconnected blocks in this graph.

## Remaining work

1. Handle general feasible dense pairwise marginal constraints with a practical
   normalization and sampling method.
2. Integrate this partition prior into an explicit coalescent hierarchy and
   evaluate posterior computation. Multiplying an existing STACEY tree prior by
   this mass generally changes the partition marginals again. Integration
   must account for the existing induced partition distribution.

[Apache-2.0](LICENSE).
