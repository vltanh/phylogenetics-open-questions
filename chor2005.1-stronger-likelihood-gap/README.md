# Claimed: explicit hardness thresholds under two likelihood conventions

**Question:** `chor2005.1` (2005), Maximum likelihood.

Draft date: 29 November 2026 (America/Chicago).

**Status: Claimed — a consequence of published results, with a source-reviewed,
uncompiled Lean draft.** The request for *a larger constant* is already answered
by combining existing literature. This package does not claim a new PCP theorem
or a new vertex-cover gap.

| Objective in binary CFN | Hard fixed approximation factors, unless P = NP |
| --- | --- |
| Modified cost `-log(2^k P(X))`, as in the source | Every `1 < q < 250/249 ≈ 1.004016064` |
| Ordinary cost `-log P(X)` | Every `1 < q < 1951/1946 ≈ 1.002569373` |

Endpoints are excluded. Both statements concern variable topology and shared
edge probabilities, fully observed binary alignments, and solution-output
approximation. They also hold when probabilities are required to be strictly
between zero and one half, interpreting the optimum as an infimum.

The stronger modified bound combines the four-regular cover gap of
Chlebík–Chlebíková, the exact incidence-parsimony equality of Hauptmann–Lamp,
and Roch's approximation transfer. The ordinary bound uses Chor–Tuller's cubic
sparse reduction, where the root term is only `n log 2`. The much larger root
term in Roch's padded alignment prevents transferring the stronger factor to
the ordinary cost. These conventions are central, not interchangeable.

## Contents

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Source and reduction audit](source-audit.md), including precise prior-work
  credit, publication dates, input counts, and source typographical issues.
- [Question selection audit](selection-audit.md), covering existing main-tree,
  history, branches, and all-state PR work.
- [Exact checks](checks/verify.py): rational thresholds, finite margins,
  smoothing with exhaustively summed latent assignments, and package alignment.
- [Lean project](lean/): explicit proofs of all **new numbered mathematical
  statements** in the paper; no custom axioms or proof placeholders outside the
  intentionally incomplete Palomar Challenge.
- [Palomar metadata](lean/palomar/LikelihoodGap/formalization.yaml), independent
  Challenge/Solution, comparator configuration, and an axiom-audit entry point.
- [Submission instructions](submission/README.md) and deterministic archive
  preparation script. The package is prepared for submission, not submitted.

## Exact formal scope

Lean proves the conditional transfer, strict numerical budgets, error robustness,
root-normalization identity, common-offset limitation, and a finite-likelihood
smoothing theorem with an explicit tolerance. The latter applies to actual CFN
likelihoods by summing compatible vertex assignments with weight one half.

The published graph gaps, incidence-parsimony reduction, Chor–Tuller asymptotic
estimate, and Roch polynomial-time reduction are **external paper inputs**.
They are not axioms in the Lean code and their computational complexity is not
formalized. The paper clearly distinguishes its literature-based NP-hardness
consequences from its fully written conditional and analytic proof targets.

Lean compilation, kernel checking, Comparator, and NanoDa were not run, as
requested. Source review and exact numerical checks are not a substitute for
kernel verification. No claim of a compiled proof is made.

## Reproduce

```sh
python3 checks/verify.py
python3 lean/scripts/sync_palomar.py --check
python3 submission/package.py
```

To perform the deferred formal checks in an environment with Lean dependencies:

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
```

The project pins Lean/Mathlib `v4.37.0-rc1`, following the reference package
`fischer2025-perfect.3-fixing-taxon-extremum`. Comparator and NanoDa commands
depend on the submission environment and have not been represented as run.

## What remains open

A stronger ordinary-cost bound requires more than padding or adding the same
constant to all scores. Extending the degree-three sparse likelihood estimate to
degree four is a concrete next target. This package does not prove that extension,
hardness at either endpoint, a sharp approximation threshold, or a result for
arbitrary substitution models.

Prepared by an AI-assisted research workflow at the repository maintainer's
request. Sources retain credit for their results; no author endorsement or human
line-by-line review is asserted.
