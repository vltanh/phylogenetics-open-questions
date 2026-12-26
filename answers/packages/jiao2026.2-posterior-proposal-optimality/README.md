# Posterior proposals are optimal for model probabilities

**Status: Claimed**, in the reversible Metropolis–Hastings setting of
[`jiao2026.2`](https://arxiv.org/abs/2607.07188). The result allows any finite
number of models, with parameters in arbitrary measurable spaces.

At fixed stationary average model-proposal probabilities, proposing the new
parameters independently from the new model's conditional posterior minimizes
asymptotic variance for every model-dependent statistic simultaneously. Competing
proposals may depend on the old parameters. A sharp identity separates the loss
from insufficient accepted flow and the loss from parameter memory, and gives an
equality criterion for each statistic.

This is an oracle optimality characterization; exact posterior proposals need not
be computationally available. It compares variance per transition. Nonreversible
chains, adaptive chains, parameter-dependent observables, and cost per second are
outside the statement.

## Deliverables

- [Paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Research and prior-work audit](RESEARCH.md).
- [Formal scope and verification record](VERIFICATION.md).
- [Lean definitions](lean/PosteriorOptimality/Defs.lean),
  [variational proof](lean/PosteriorOptimality/Variational.lean), and
  [finite flow transport](lean/PosteriorOptimality/Flows.lean).
- [Independent exact-rational checks](checks/verify.py).
- [Palomar Challenge](lean/palomar/PosteriorOptimality/Challenge.lean),
  [Solution](lean/palomar/PosteriorOptimality/Solution.lean),
  [metadata](lean/palomar/PosteriorOptimality/formalization.yaml), and
  [submission archive](submission.zip).

## Prior work and contribution

Norets (2021) proves conditional-posterior optimality for adjacent nested models
with a particular refresh scheme. Davies et al. (2023) establish the marginal
acceptance property of exact transport proposals. Conditional-posterior proposals,
Metropolis balance, Peskun comparison and the variance variational formula are
credited foundations. Andrieu and Vihola (2016), Lemma 16 and Theorem 17, already
provide the variational and restricted-test-function comparison machinery.
The contribution is its application to model-proposal capacities without
the nesting/singleton/refresh restrictions, plus the exact two-part variance loss.

## Reproduce

```bash
python checks/verify.py
python checks/package.py --check
cd docs
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

The package script can regenerate standalone targets and the deterministic ZIP.
It checks copied definitions, synchronized theorem headers, metadata, proof-body
admission scans and archive hashes. These are **static checks**.

Lean/Mathlib `v4.37.0-rc1` built successfully. All 25 Solution targets passed the axiom audit with dependencies limited to `propext`, `Classical.choice`, and `Quot.sound`.

 Standard reversible-Markov-operator
interpretation, the spectral variance identity and general-state integral transport
are explicit foundations outside the supplied deterministic Lean development.
The paper and formal statements use the same comparison argument. See `VERIFICATION.md` for the exact boundary.
