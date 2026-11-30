# Stochastic associativity forces deterministic semilattices

**Catalogue status: Partial. Main algebraic result: Claimed.**

Question `delucchi2020.3` asks whether probabilistic consensus can satisfy
probabilistic versions of Pareto and stability. The original question does
not fix the probabilistic axioms. This package classifies the exact
independent-call interpretation on every finite state set.

**Theorem.** A finite stochastic binary operation that is commutative,
unanimous (`K(x,x)=δx`) and associative in distribution is deterministic.
Its unique outputs form a commutative, idempotent, associative operation.

Consequently, the published Delucchi–Hoessly–Paolini deterministic obstruction
also rules out neutral, anonymous, unanimous, exactly associative stochastic
rooted-tree consensus preserving unanimous rooted triples on five or more taxa.
Their deterministic obstruction is an explicit external input, not reproved here.

The positive contrast is classical: selecting a uniform input tree preserves
every unanimous feature and commutes exactly with restriction. Retaining one
sampled tree **and its count** permits associative pooling by reservoir sampling.
Neither input resampling nor reservoir sampling is claimed as a new algorithm.

## Deliverables

- [Paper source](docs/paper.tex), with a complete elementary proof and exact scope.
- [Lean source](lean/StochasticConsensus.lean), using literal finite real
  probability tables and the same proof as the paper.
- [Source and novelty audit](docs/SOURCES.md).
- [Paper–Lean correspondence](docs/CORRESPONDENCE.md).
- [Exact independent checks](checks/verify.py).
- [Independent Palomar Challenge](lean/palomar/StochasticConsensus/Challenge.lean),
  [Solution](lean/palomar/StochasticConsensus/Solution.lean),
  [Comparator configuration](lean/palomar/StochasticConsensus/comparator.json),
  and [v0.4 metadata](lean/palomar/StochasticConsensus/formalization.yaml).
- [Submission instructions](docs/PALOMAR.md), [source-audit report](checks/source_audit.json),
  and reproducible archive/manifest in `submission/`.

The proof uses a finite splitting argument for commuting projections; no spectral
representation or conclusion of determinism is assumed. All real probability
tables are covered, including irrational coefficients and arbitrary output supports.

## Verification boundary

Lean is source-reviewed and **uncompiled**, as requested. No kernel acceptance,
executed axiom audit, Comparator run, Palomar submission, or external peer review
is claimed. The generic obstruction-transfer theorem includes the prior
deterministic theorem as a literal hypothesis. Tree objects and that external
five-taxon computation are not encoded by this package.

The exact checks covered 8,728 finite probability tables, 1,920 empirical
pushforward comparisons, 444 unanimous-feature cases and 3,375 positive-mass
pooling identities. The unrestricted real-coefficient result is proved in the
paper; these finite checks are supporting evidence. The textual submission
audit confirms 19 matching Challenge/Solution targets, zero admissions in the
proof sources, identical copied definitions, pinned dependencies and valid
v0.4 metadata. Its 19 intentional Challenge holes are not proof admissions.

Approximate stability, coupled randomness, hidden state, and alternative
distribution-valued composition remain outside the result; hence the catalogue
status is **Partial**, despite the complete exact-model classification.
