# Manuscript and Lean statements

The [manuscript](paper.pdf) uses rooted binary trees and a map from distinct gene copies to species. The [Lean definitions](../lean/ReconciliationUncertainty/Defs.lean) represent each tree by ordered children. Each unordered split has one representative in a transition table. Queries about its mass accept either order. Sets in a projected gene split can overlap. The projection keeps leaf multiplicity.

A law is a finite list of real weights and trees. Its average is the weighted sum. The linear identities therefore apply to unnormalized mixtures as well. Probabilities require nonnegative weights summing to one. The species tree covers every projected gene leaf. The flag `stem` selects presence at the species root when true.

## Proofs

The [alignment table](../lean/palomar/ReconciliationUncertainty/formalization.yaml) names the [targets](../lean/palomar/ReconciliationUncertainty/Challenge.lean) and their proof files.

| Manuscript | Lean argument |
| --- | --- |
| Theorem 1 | [Cross](../lean/ReconciliationUncertainty/Cross.lean) telescopes the containment indicators. [Local](../lean/ReconciliationUncertainty/Local.lean) identifies an LCA by the smallest containing clade and counts speciation, duplication and sister losses. [Factor](../lean/ReconciliationUncertainty/Factor.lean) expands depths over species splits, bounds the natural-number subtraction and equates the direct path score with (1). |
| Theorem 2 and sensitivity | [Merge](../lean/ReconciliationUncertainty/Merge.lean) proves optimal substructure and the lower bound with equality exactly at tight splits. [Decision](../lean/ReconciliationUncertainty/Decision.lean) compares actual expected costs under a tight certificate. It bounds the error in the reduced score by the split count times the weight error and proves the regret and strict-gap bounds. |
| Theorem 3 | [Flow](../lean/ReconciliationUncertainty/Flow.lean) normalizes conditional split probabilities using a designated child label. A recurrence with depth bounded by the size of the copy set recovers clade and split masses. Any normalized law on the full copy set obeying the conditional rule on its positive clades has those marginals. |
| Variable copy sets | [Pair](../lean/ReconciliationUncertainty/Pair.lean) transfers symmetric split scores, identifies the singleton root residual and gives the stem counterexample. Distinct copies contribute to orthology exactly at a separating speciation. If either copy is absent, their indicator is zero. |
| Event distributions and Theorem 4 | [Gen](../lean/ReconciliationUncertainty/Gen.lean) proves the generating function identities at real arguments for the leaf, stem, independent join and conditional split mixture. [Example](../lean/ReconciliationUncertainty/Example.lean) checks the equal split masses, means and variances of the specified laws. |
| Theorem 5 | [Noise](../lean/ReconciliationUncertainty/Noise.lean) factors the likelihood and telescopes the inside ratios. [Evidence](../lean/ReconciliationUncertainty/Evidence.lean) derives evidence and posterior weights for normalized product laws. [Table](../lean/ReconciliationUncertainty/Table.lean) derives normalization from local probabilities by expanding the reachable rows. Its `table_posterior` proves positivity of the inside values and the posterior identity from the model and inside equations. [Decision](../lean/ReconciliationUncertainty/Decision.lean) integrates the conditional risk inequality over reports. |

## Scope of the checks

The real-valued certificate uses only splits retained after feasibility pruning. The paper supplies construction by minimization, backtracking, subset transforms and the operation count. Lean checks the optimality criterion for any such table. The term independent of the species topology cancels in comparisons.

The noisy model uses one row per reachable clade. Each listed split partitions its parent and has smaller children. The Lean expansion uses the number of copies as a recursion bound. The paper identifies the generated split probabilities conditional on reaching a clade by the sampling rule. It interprets the generating function coefficients and the independent product law in Theorem 4. The [exact checks](../checks/noisy.py) compare the posterior to direct likelihoods on complete trees and reproduce the MAP decision example. The [reconciliation checks](../checks/verify.py) include the change in posterior probabilities when an empirical prior is replaced by its conditional clade distribution.

[Bayzid and Warnow](https://doi.org/10.1186/s13015-017-0120-1) give the biological loss conventions in Theorem 3 and Lemma 8 and pose the question in the conclusion. [De Oliveira Martins et al.](https://doi.org/10.1093/sysbio/syu082) use weighted gene tree frequencies. [Larget](https://doi.org/10.1093/sysbio/syt014) and [Berling et al.](https://doi.org/10.1371/journal.pcbi.1012789) supply the background on conditional clade distributions. These references motivate the definitions. The Lean proofs do not assume their results.
