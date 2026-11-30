# Exactly calibrated expert partition priors on forests

**Status: Partial.** Question [`jones2014.3`](../../questions.tsv), also repeated as
`jones2017.3`, asks for species-delimitation priors encoding taxonomists' expert
knowledge. This package gives an exactly calibrated construction for any number
of individuals when the elicited pairs form a forest. Arbitrary dense inputs and
integration into STACEY remain outside the result.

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
completion rule; they are not extra input constraints.

Forests are exactly the graphs on which **every** binary equality pattern is
realizable. A cycle can ask for all but one of its pairs to be equal while the
last is unequal, contradicting transitivity. This does not mean all marginal
assignments on cyclic graphs are impossible.

For a connected elicitation tree, a pattern with `k` unequal edges has `Bell(k)`
completions. The general forest count and a quadratic-size integer recurrence
give exact evaluation and an exact sampler. The sampler draws edge indicators
and then a uniform compatible partition using an integer rank. It needs neither
MCMC nor rejection sampling. The quadratic bound counts arithmetic operations;
the integers have nonconstant bit length.

## Literature and novelty boundary

The broad request was **partially addressed in the literature**. In his
[2016 technical note](https://indriid.com/2016/2016-04-18-priors-pairs.pdf), Jones
already proposed a prior built from spanning-tree products and explicitly
reported shifts between the elicited and induced pairwise probabilities. We
therefore do not claim the first expert-informed prior.

The graphical Bell counts are classical; see
[Galvin and Thanh (2013)](https://doi.org/10.37236/3170). Uniform probability
lifting through finite fibers is elementary existing mathematics. The claimed
contribution is the exact calibration construction, its full forest scope, and
a concrete exact completion sampler directed at the species-delimitation
question. No repository attempt was found after exact-ID and semantic searches;
the search scope and excluded candidates are in [RESEARCH_NOTES.md](RESEARCH_NOTES.md).

## Deliverables and verification

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Lean project](lean/) with a statement-by-statement
  [alignment record](lean/ALIGNMENT.md).
- Palomar Challenge, Solution, comparator configuration and formalization
  metadata under `lean/palomar/`.
- [Exact implementation](checks/forest_prior.py) and
  [independent enumeration checks](checks/verify.py).
- [Palomar submission archive](palomar-submission.zip), accompanied by
  [SHA256SUMS](SHA256SUMS). The project path inside the archive is
  `jones2014.3-calibrated-forest-priors/lean`.

**Lean status:** manually reviewed draft, **not compiled**. No kernel or
comparator verification is claimed. The Palomar files are prepared for review
and submission; no external submission has been made. Source-level audits and
exact-rational program checks are separate from Lean verification.

The Python check passed on 75 small graphs for the forest characterization,
63 forest instances, 6,270 partition evaluations and 603 fibers. It checks
normalization, all joint pattern probabilities, all elicited marginals, every
completion rank, endpoint probabilities, and Bell counts. These finite checks
do not replace the arbitrary-size proofs.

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

Commands for future kernel validation, **not run for this draft**:

```sh
cd lean
lake exe cache get
lake build ForestPrior Palomar
python3 scripts/audit_axioms.py
lake env lake comparator --config=palomar/ForestPrior/comparator.json
```

The Lean/Mathlib version is pinned to `v4.37.0-rc1`, following the requested
reference layout. `lean/SOURCE_CHECK.json` records the source-only checks.

Example with rational probabilities:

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
   this mass generally changes the partition marginals again; correct integration
   must account for the existing induced partition distribution.
3. Compile and audit the Lean draft, run the Palomar comparator, and obtain
   independent mathematical and biological review.

The-Anh Vu-Le directed the work. AI agents wrote and reviewed this research
draft and implementation; no human line-by-line review is claimed.
License: [Apache-2.0](LICENSE).
