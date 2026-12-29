# Selection and prior-attempt audit

Audit date: 2026-11-29 (America/Chicago). Catalogue snapshot:
`0960bcc7ac47dc7e28b8be676aaefecac5665507`.

The family **Statistical inference and optimization in tree spaces** contains 45 rows:
33 theoretical and 12 experimental. This round selects only theoretical questions.

## Priority order

1. **miller2015.2** (2015): certify the error of the inductive mean at a data-dependent stop.
   This is the oldest selected question and has an immediately useful algorithmic output.
   Brunel--Serres (2024), Section 3.3, already gives fixed-budget PAC guarantees; those
   guarantees are prior work. The selected direction is a sharp deterministic certificate
   computed from the realized path and a transport bound.
2. **penn2023.6** (2023): compute the continuous tree objective and its whole gradient
   with cubic arithmetic work and quadratic storage. Ordinary reverse differentiation
   and its cubic-time implication are credited, including the authors' existing code.
   The selected contribution is a concrete reversible recurrence and its storage guarantee.
3. **takazawa2022.5** (published 2024): characterize the bend-at-boundary density class
   and repair estimation before extending it. A finite union of stretched-star convex
   models and deterministic nonuniqueness at symmetric samples are the selected direction.
   This exposes a limit of the proposed convex uniqueness argument; it does not refute an
   almost-sure uniqueness statement for continuously sampled data. This is a partial answer
   to the broader shape-constraint question.

The exact result status and formal scope are stated separately in each question package.
Priority reflects age, tractability and usefulness; it does not certify publication priority.

## Repository search

Read all 286 open and closed pull-request records available at the initial audit, fetched
all 307 remote branch heads without blobs, and inspected every head's top-level directories.
Also read the default-branch catalogue, draft list, README, complete reference layout,
and the bodies of earlier multi-question geometry PRs. The selected question IDs did not
occur as prior question directories in this search.

Existing work in this family was excluded:

| Question | Existing record |
| --- | --- |
| `miller2015.1` | [PR 281](https://github.com/vltanh/phylogenetics-open-questions/pull/281), vistal-boundary degrees |
| `miller2015.6` | [PR 147](https://github.com/vltanh/phylogenetics-open-questions/pull/147), symmetric mean refinement |
| `penn2023.5` | [PR 18](https://github.com/vltanh/phylogenetics-open-questions/pull/18), compatible ordering counts |
| `willis2019.3` | [PR 225](https://github.com/vltanh/phylogenetics-open-questions/pull/225), uncertainty pooling |

Related work was also checked. [PR 44](https://github.com/vltanh/phylogenetics-open-questions/pull/44)
already contains an exact open-book hull construction and a conic mean formulation.
Those constructions must be credited if used; they are not new results of this round.
[PR 246](https://github.com/vltanh/phylogenetics-open-questions/pull/246) already treats
two-dimensional open-book PCA.

## Literature exclusions and deferred directions

- `barden2013.1`: Barden--Le--Owen (2018), DOI
  [10.1007/s10463-016-0582-9](https://doi.org/10.1007/s10463-016-0582-9),
  extends the earlier four-leaf analysis to arbitrary leaf counts in top-dimensional
  and codimension-one strata. This is existing progress, not a new result.
- `barden2018.1`: Lammers--Nye--Huckemann,
  [Statistics for Phylogenetic Trees in the Presence of Stickiness](https://arxiv.org/abs/2407.03977),
  already develops edge-presence and two-sample tests in sticky settings.
- `miller2015.2`: Brunel--Serres,
  [Concentration of empirical barycenters in metric spaces](https://proceedings.mlr.press/v237/brunel24a.html),
  already proves finite-sample concentration and PAC guarantees for the stochastic
  finite-input barycenter algorithm. The PR must distinguish this from its pathwise certificate.
- The catalogue already records literature answers or claims for `bacak2014.1`,
  `bacak2014.2`, `miller2015.4`, `barden2018.3` and `takazawa2022.4`.
  They are not selected for a purported new solution.
- General convex-hull closure in `takazawa2022.1--3` remains a difficult geometric obstacle;
  the existing open-book theorem does not settle arbitrary tree space.
- Vistal-facet search, general cubical-complex descent, general stratified limit laws,
  differentiable label permutations, and the 2025 Brownian bridge questions were not
  chosen ahead of the three more concrete routes above. No solution is asserted for them.

Searches used the original authors' papers, later primary literature, repository histories,
and the GradME authors' implementation. Negative search results are bounded evidence;
they do not establish exhaustive novelty or independent human endorsement.

