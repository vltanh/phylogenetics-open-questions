# Selection audit

Date: 2026-11-29 (America/Chicago). Selected question: **wu2024.1**.
Catalogue family: **Spectral and algebraic reconstruction algorithms**.

## Repository screen

Read `questions.tsv` at base commit
`0960bcc7ac47dc7e28b8be676aaefecac5665507` and searched existing files/history.
Fetched all-state public PR metadata, scanning every title, body and branch
through **PR375**, including open, closed and merged states. Concurrent PR
creation shifted pages; all missing numeric IDs were fetched separately, so
coverage is the complete set 1..375. Exact candidate IDs screened were
`eriksson2005.1`, `holland2013.2`, `barton2022.9`, and `wu2024.1/.2/.3`.
There were no exact-ID matches. Semantic searches also covered sunlets,
quadratic/cycle invariants, coalescent parameter recovery, quarnets,
singular values, Z-closure and quartet imputation.

Relevant prior work that was excluded:

- PR49: anchored cycle-quarnet hardness, weighted Betweenness and subset DP
  for `huber2018.3`.
  https://github.com/vltanh/phylogenetics-open-questions/pull/49
- PR102: optimal dense qnet recognition/reconstruction for `huber2018.1`.
  https://github.com/vltanh/phylogenetics-open-questions/pull/102
- PR250: full singular-value score-collapse and information lower bounds
  for `allman2017.1`.
  https://github.com/vltanh/phylogenetics-open-questions/pull/250
- PR337: Gorenstein gluings of small CFN sunlets, a different observation
  model and question.
  https://github.com/vltanh/phylogenetics-open-questions/pull/337

No earlier repository attempt at the selected CF certificate was identified.
This records the checked snapshot; the repository can change after the audit.
The coordinating agent retains the condensed all-state audit separately.

### Publication refresh

The final refresh extended the complete all-state metadata screen through
**PR449** and inspected the root trees of **all 478 remote branches**, including
branches without a pull request. No previous `wu2024` question directory or
matching CF-image certificate was found. The two SPIn directories are this
session's separate questions. Commit/tree identifiers and the exact coverage
are recorded in `docs/repository-refresh.json`. The manuscript reports the
earlier development-time screen; this refresh supersedes its audit count.

## Why this target

Older routes were screened first. The original SVD almost-split formula has
published corrections, and easy weighted-quartet adaptations and quarnet
hardness directions were already covered by literature or repository work.
The Wu question offers a concrete complete class: all cycle sizes, explicit
quadratic invariants, exact stochastic feasibility, constructive recovery,
and every finite zero-length stratum. Basic identifiability is credited to
published work; the package claims the complete observable certificate.

See `docs/LITERATURE.md` for primary sources and `docs/COVERAGE.md` for the
formal scope. Status remains **Partial** for the full catalogue question.
