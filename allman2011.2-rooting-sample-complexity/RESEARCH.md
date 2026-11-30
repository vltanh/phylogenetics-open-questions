# Selection, novelty and remaining questions

Research date: 29 November 2026. Target: `allman2011.2` in `questions.tsv`.

## Exact question and selection

The catalogue asks: “Determine precisely how extreme (very long or very short) species tree branch lengths affect the number of gene trees needed to infer the rooted species tree reliably from unrooted gene trees.” The source is Allman, Degnan and Rhodes (2011), Section 6, p. 853, [DOI 10.1007/s00285-010-0355-7](https://doi.org/10.1007/s00285-010-0355-7).

This 2011 question was selected because an information lower bound was missing from the catalogue's account, an exact finite law was available, and a three-parameter family could expose both long- and short-branch effects. The result remains partial: the catalogue's unrestricted problem is not marked solved.

The existing catalogue annotation records the QR-STAR upper bound `O(f^-4 exp(6g) log(n/delta))`, where `f` is a shortest internal branch and `g` a longest internal path. Its source is Tabatabaee, Roch and Warnow, [QR-STAR (2023)](https://doi.org/10.1089/cmb.2023.0185). A sufficient sample bound for an algorithm does not establish that a long branch intrinsically destroys root information. The present lower bound addresses that gap on a genuine positive-length family, with the full unrooted gene topology observed.

## Avoided work

The initial candidate `tian2017-rooting.1` asks for site-pattern rooting statistics less sensitive to the molecular clock. Its primary source is [Tian and Kubatko (2017)](https://doi.org/10.1186/s12862-017-1108-7). We stopped that direction after finding the generic rooted identifiability result for extended exchangeable models in Allman, Long and Rhodes, [Phylogenomic Models from Tree Symmetries (2024)](https://doi.org/10.1137/23M1558872), Theorem 7.2, with alphabet size at least four. That is substantial prior progress in the intended nonclock direction. Their appendix also identifies an exceptional Jukes–Cantor case for the displayed triple invariants; rederiving the generic published result would not satisfy the requested novelty criterion. No universal failure of nonclock MSC rooting is inferred from reversible single-tree observations.

Repository searches and parent-agent inspection found no existing `allman2011.2` PR. The most relevant prior PRs were distinguished as follows:

| Existing work | Why this contribution is different |
| --- | --- |
| [PR #16](https://github.com/vltanh/phylogenetics-open-questions/pull/16) | A six-taxon split root classifier with an error certificate; it does not establish the complete-observation minimax barrier on this quintet family. |
| [PR #47](https://github.com/vltanh/phylogenetics-open-questions/pull/47) | Rooted-triple/GLASS finite-sampling and branch-length/reconciliation results, with a different observation experiment. |
| [PR #88](https://github.com/vltanh/phylogenetics-open-questions/pull/88) | Quintet metric recovery and identifiability, rather than a finite-sample minimax lower bound. |
| [PR #58](https://github.com/vltanh/phylogenetics-open-questions/pull/58) and [PR #89](https://github.com/vltanh/phylogenetics-open-questions/pull/89) | Existing nonclock site-pattern and logDet work; these helped rule out duplicated directions for the abandoned Tian candidate. |

The related Palomar [ADR identifiability formalization](https://palomar-registry.org/entry?id=PALOMAR-2026-10-04-000005&version=1) concerns the published species-tree identifiability theorem. The present result quantifies information loss at finite sample size; it does not claim new identifiability or a new coalescent probability table.

Primary-literature searches included `"unrooted gene trees" "lower bound" rooting sample complexity`, `"rooting" "coalescent" "Hellinger"`, and `"rooted species tree" "exponential" "samples" lower`. The identified comparisons were QR-STAR's upper bounds and lower bounds in different observation models. We found no prior matching `exp(x+5y)/(1-exp(-6z))^2` full-topology rooting result. This is a bounded novelty search, not a proof of bibliographic completeness.

## What is new and what is reused

The reused input is ADR's complete fifteen-category coalescent law (Appendix B.2 and Table 5). The standard finite-testing inequalities are proved directly in the draft rather than cited as new statistical principles.

The contribution is the exact affinity for two rootings of this positive-length family, its uniform scale throughout all three branch regimes, the resulting lower bound against every randomized full-observation estimator, and the matching minimax likelihood test. All three parameters remain variable; no zero-length limiting species tree is used as the actual instance. The law's three changed pairs include both the large `A` pair and two small `C` pairs, preventing the rare informative outcomes from being discarded in the bound.

The exact classifier and risk recursion make the result directly evaluable. Their general program correctness and bit complexity are not formalized; the source theorem concerns the finite categorical likelihood test and arbitrary competing tests.

## What remains open

1. Determine the worst family over all rooted quintets and the sharp leading constants of its minimax threshold.
2. Determine the optimal dependence on the number of taxa, shortest branch and longest path. Simply adding taxa to these instances is insufficient: the added gene-tree topology can supply root information.
3. Design and analyze an efficient general rooting estimator matching the full minimax rate on broad classes of trees with unknown branch parameters.
4. Extend the information calculation to multiple lineages per species, imperfectly estimated gene topologies, or observations retaining gene branch lengths.
5. Compile and independently kernel-check the Lean draft, run the axiom audit and Comparator/NanoDa, and obtain specialist review of the theorem and novelty.

The current result was strengthened from a one-parameter obstruction to a uniform three-parameter theorem, from a selected statistic to the complete fifteen-cell experiment, and from a one-sided lower bound to a matching finite-sample minimax test. Further general-tree extensions were stopped rather than asserted without a law-level argument.
