# Verification record

Date: 2026-11-29. Status: source-reviewed, uncompiled Lean draft.

## Completed

- Independent agent review of the common pair/triple reparameterization, all-sites
  fourth-moment gap, exact conditional representability criterion, sharp strict
  obstruction threshold, and finite epsilon boundary certificate.
- Exact rational checks on 561 parameter configurations, including independent
  beta-moment reconstruction of all 16 quartet patterns and every marginal on at
  most three alleles. Results: `checks/verification.json`.
- Exact synchronization of standalone definitions and all 23 Challenge/Solution
  theorem signatures; source scan for proof holes and custom axioms outside the
  intentional Challenge specifications.
- Submission metadata validation against the published v0.4 schema. Results and
  schema digest: `checks/integration-report.json`.
- Two-pass LaTeX rendering, no unresolved references or overfull boxes, and visual
  review of all six manuscript pages.
- ZIP integrity and SHA-256 manifest checks.

## Scope

The Lean source formalizes the finite algebraic moment model and its boundary
certificates. The paper identifies the coalescent/diffusion construction, beta
moment integration, and graph-witness existence as background bridges outside
that formal core. The numbered analytic claims map to the Lean targets in the
paper's correspondence table.

Lean compilation, elaboration, kernel/axiom auditing, Comparator, and NanoDa have
not been run. No human peer review, exhaustive novelty certification, general
SNAPP consistency result, or external Palomar submission is claimed.
