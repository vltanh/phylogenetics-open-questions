# Research audit and selection

Audit date: 2026-11-29 (America/Chicago).

## Repository audit

Base: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.
The root session cloned all remote branches, inspected 309 remote references
(including `origin/HEAD`), collected 470 distinct question directories, and read
all 286 PR title/body records available at the snapshot, including closed PRs.
It searched `jiao2026` and the competing candidate IDs in PRs and in every
reference's README, research notes and paper source. No prior `jiao2026` work
was found. The source preprint was downloaded directly from arXiv and read,
including Section 2, Discussion p.10 and Supplement SI4.

Earlier Bayesian work was excluded: per-branch loss, squared-path estimators,
truncated RF (PR #111), posterior amalgamation (PR #112), steppingstone bias
(PR #118), and MC3 barriers (PR #60). Other agents in this batch own
`spade2020.3`, `whidden2015.3`, and `lewis2014.2`.

Older questions were prioritized first. Yang's shrinking-prior proposal and exact
likelihood Hessians have substantial later literature answers, recorded in the
companion missing-data audit. The explicit 2026 optimality conjecture was selected
as an additional tractable characterization after that initial audit.

## Primary source and intended question

- Jiao, Flouris and Yang (2026), arXiv:2607.07188v1, page 10:
  https://arxiv.org/abs/2607.07188 .
  The question asks whether posterior parameter proposals are optimal for
  estimating model probabilities beyond the singleton/two-model analysis.
- The source defines state space, the model/parameter proposal and MH kernel
  in equations (1)–(3), stationary block transition probabilities in (5), and
  variance-based efficiency in (8)–(11). Supplement SI4 explicitly restricts its
  optimization to reversible chains. Our theorem uses the same per-transition
  convention and gives no wall-clock efficiency claim.

## Prior results checked

1. Norets (2021), *Optimal Auxiliary Priors and Reversible Jump Proposals for a
   Class of Variable Dimension Models*, Econometric Theory 37:49–81,
   DOI https://doi.org/10.1017/S0266466620000018 . Full author manuscript:
   https://anorets.github.io/papers/optretrsampling.pdf .
   Section 5, Theorems 1–2 and Appendix A prove acceptance/variance optimality
   for adjacent nested submodels, preserving the smaller model's parameters and
   imposing the refresh composition (11). The conclusion is not the unrestricted
   model-subspace comparison proved here. We credit rather than rebrand it.
2. Davies, Salomone, Sutton and Drovandi (2023), *Transport Reversible Jump
   Proposals*, PMLR 206:6839–6852,
   https://proceedings.mlr.press/v206/davies23a.html . Full paper inspected,
   especially Proposition 1: exact transports produce marginal model acceptance
   probabilities. That construction and its marginalization insight are known.
3. Peskun (1973), DOI https://doi.org/10.1093/biomet/60.3.607 , and Tierney
   (1998), DOI https://doi.org/10.1214/aoap/1027961031 : established reversible
   variance comparison foundations. Full-state posterior-proposal kernels do not
   in general dominate a competing full-state kernel off the diagonal. Restricting
   the variational test functions resolves that obstruction for model statistics.
4. Gagnon and Doucet (2021), *Nonreversible Jump Algorithms for Bayesian Nested
   Model Selection*, DOI https://doi.org/10.1080/10618600.2020.1826955 :
   nonreversible methods can outperform reversible counterparts. Our restriction
   to reversible complete transitions is material.
5. Chowdhary, Milinanni, Chung and Newman (2026), *Exploiting Exact Conditionals
   Improves Conditioning*, https://arxiv.org/abs/2608.27884 . Full primary PDF
   inspected, especially (3.8), Proposition 5.1 and Theorem 5.2. Their MarCo versus
   OneBlockMH comparison assumes exact independent conditional draws in both
   proposals and changes the rejection refresh. It does not compare arbitrary
   parameter-dependent competing proposals. For model-only statistics, those two
   particular kernels already have the same marginal model sequence.
6. Andrieu and Vihola (2016), *Establishing some order amongst exact
   approximations of MCMCs*, DOI https://doi.org/10.1214/15-AAP1158 ; full
   primary manuscript https://arxiv.org/abs/1404.6909 inspected. Lemma 16 gives
   the variational representation; Theorem 17 orders variance using energy
   bounds at selected Poisson/resolvent functions. The generic variational
   principle and restricted-test-function comparison are therefore prior work.
   Their main application is pseudo-marginal noise ordering. The claimed
   contribution here is the explicit application to arbitrary trans-model
   proposal capacities, together with the exact capacity/memory identity.

Searches included exact-title and DOI queries, posterior-proposal optimality,
reversible-jump asymptotic variance, coarse-chain variance comparison, collapsed
chain variational principles, and ideal/transport RJ proposals. Both available
search engines were used. No published theorem with the full stated scope was
identified. This is a targeted research audit, not exhaustive novelty certification.

## What is established

- Any finite model set, arbitrary conditional parameter distributions.
- Competitors with parameter-dependent model/parameter proposals, compared at
  their stationary averaged model-proposal matrix.
- Simultaneous optimality for all centered model-dependent functions.
- Infinite competing variance is allowed by the variational upper-bound transfer.
- Exact flow/memory loss and equality criterion when Poisson solutions exist.
- No assertion that independent posterior proposals are the only optimizers.

## Remaining work

- Independent mathematical and publication-priority review.
- Lean elaboration/kernel checking, Comparator and NanoDa.
- Formal instantiation of the standard general-state Markov-operator framework.
- Practical approximation schemes with a cost-normalized guarantee.
- Nonreversible/adaptive samplers are separate questions, not gaps concealed by
  the reversible theorem.

No external submission or author contact was made.
