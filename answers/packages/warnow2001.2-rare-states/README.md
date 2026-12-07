# Rare states and absolute convergence of true-tree selection

The [paper](docs/paper.pdf) and [TeX source](docs/paper.tex) resolve [Warnow, Moret and St. John's true-tree selection question](../../../questions/warnow2001.2.json) under their determinant-only General Markov definition and [Erdős et al.'s root-positivity question](../../../questions/erdos1999-part2.4.json). Two supplied candidate trees share a known uniform root and identical directed determinant lengths. Their depth is at most two in the sense of Erdős et al. and fixed-error selection requires exponentially many sites.

In the equal-input submodel with a known uniform root distribution and generating fidelities bounded away from zero and one, continuous likelihood has a sufficient sample size polynomial in the number of taxa and linear in inverse total minor-state mass, up to logarithms. The guarantee includes data-dependent candidate lists that contain the generating law.

The determinant, finite coupling inequality, IID testing, stem marginal, rare-event budget, Hellinger event bound, edge correlation, quartet covariance gap, and likelihood-tail bound for a finite cover have Lean proofs. The likelihood tail assumes normalized fitted laws and a finite cover with pointwise dominance and Hellinger separation. The manuscript gives the tree-specific coupling, bounded-depth construction, short linked-quartet construction, covariance hypotheses for the tree model, and construction of the global rounded cover.

- `python checks/verify.py` evaluates paired tree distributions, quartet covariances and the event-discrepancy bound.
- Run `lake build` and `lake env lean scripts/Audit.lean` in `lean/` to check the Lean package and axiom dependencies.
- `palomar-source.zip` contains the Lean project, [Comparator configuration](lean/palomar/RareStateSelection/comparator.json) and [formalization metadata](lean/palomar/RareStateSelection/formalization.yaml).

Warnow, Moret and St. John posed the true-tree selection question. Erdős, Steel, Székely and Warnow posed the root-positivity question. The-Anh Vu-Le directed the work. OpenAI Codex assisted with mathematical drafting, finite checks, formalization and source review.
