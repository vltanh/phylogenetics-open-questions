# Bayesian gene-tree question selection

Checked 29 November 2026 against `questions.tsv` and the main tree at
`0960bcc7ac47dc7e28b8be676aaefecac5665507`, repository branches, and PRs through #104.
There are 155 theoretical rows in the Bayesian inference family. Catalogue status
alone is not treated as evidence that a question remains open.

## Priority and parallel assignments

1. **`huggins2011.4` (2011): truncated RF Bayes estimation.** First priority because
   the target has an exact finite-sample objective and can yield executable algorithms
   for arbitrary taxon counts. The retained-sample characterization supports local
   clique search, a polynomial algorithm at every fixed cap, and a complete cap path.
   This question differs from the already worked squared-path question `huggins2011.1`.
2. **`huelsenbeck2001.4` (2001): combining overlapping tree posteriors.** The broad
   direction already has substantial published work, notably Ronquist et al. (2004)
   and Karcher, Zhang and Matsen (2024), DOI 10.1007/s11538-024-01338-5. The fresh
   target is the exact unrestricted forward-KL optimum on common-core taxon covers,
   an explicit tree sampler, and all optimal local marginals. This does not identify
   the posterior of the pooled sequence data or settle arbitrary overlap patterns.
3. **`xie2011.1` (2011): steppingstone log-evidence bias.** The precise target is a
   finite-sample criterion and a concrete obstruction to choosing the number of stones
   from data dimensions alone. Independent exact power-posterior draws isolate
   estimator bias from additional MCMC convergence errors.

Three agents worked on separate questions; the coordinating agent checked source
papers, reviewed theorem scope, and independently tested the first two constructions
on actual finite phylogenetic tree spaces.

## Prior-work exclusions

- [PR #14](https://github.com/vltanh/phylogenetics-open-questions/pull/14):
  `huggins2011.1`, the unresolved squared-path Bayes estimator.
- [PR #26](https://github.com/vltanh/phylogenetics-open-questions/pull/26):
  `holder2008.1`, posterior per-branch-loss complexity.
- [PR #60](https://github.com/vltanh/phylogenetics-open-questions/pull/60):
  `mossel2005.1` / `mossel2006.4`, fixed-temperature-ladder MC3 barriers.
- Main already contains the hyperbolic decoder, landmark placement, and differentiable
  neighbor-joining work for the relevant Macaulay questions.
- Broad older requests for Bayesian tree summaries, clock relaxation, and guided
  proposals were not selected merely because their catalogue rows say open.
- `zwickl2004.3` was screened but not developed: basic posterior-tail inheritance
  would need a sharper contribution beyond existing prior-sensitivity and tail-paradox
  work before meriting a new paper.

## Research status

These are research drafts with explicit scope, not claims of independently established
historical novelty. Primary-source searches found no exact duplicate of the proposed
scoped results, but do not prove exhaustive novelty. The Lean sources are reviewed
and uncompiled; compilation, kernel/comparator checks and Palomar submission are
separate outstanding steps. Each developed question has its own directory and PR.
