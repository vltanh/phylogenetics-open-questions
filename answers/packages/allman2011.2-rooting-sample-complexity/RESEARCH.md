# Selection, novelty and remaining questions

Research dates: 29–30 November 2026. Target: `allman2011.2` in `questions.tsv`.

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

The contribution is the exact affinity for two rootings of this positive-length family, its uniform scale throughout all three branch regimes, the lower bound against every randomized full-observation estimator, a matching signed-count test that does not use branch parameters, and the explicit full-observation extension to every taxon count. All three parameters remain variable; no zero-length limiting species tree is used as the actual instance. The law's three changed pairs include both the large `A` pair and two small `C` pairs, preventing the rare informative outcomes from being discarded in the bound.

The exact classifier and risk recursion make the result directly evaluable. Their general program correctness and bit complexity are not formalized; the source theorem concerns the finite categorical likelihood test and arbitrary competing tests.

## What remains open

1. Determine the worst family over all rooted quintets and the sharp leading constants of its minimax threshold.
2. Determine the optimal general dependence on taxon count, shortest branch and longest path. The new arbitrary-clade family gives a lower bound at every taxon count with an isolation-stem cost; it does not solve the full joint worst-case problem or give matching bounds for all shorter stems.
3. Extend the parameter-free signed-count test from the specified two candidate root families to a general rooting search, with matching rates on broader classes of trees.
4. Extend the information calculation to multiple lineages per species, imperfectly estimated gene topologies, or observations retaining gene branch lengths.
5. Compile and independently kernel-check the Lean draft, run the axiom audit and Comparator/NanoDa, and obtain specialist review of the theorem and novelty.

The first version was strengthened from a one-parameter obstruction to a uniform three-parameter theorem, from a selected statistic to the complete fifteen-cell experiment, and from a one-sided lower bound to a matching finite-sample minimax test.

## Extension completed on 30 November

The continuation established a full-law arbitrary-taxon extension. Replace taxon a by any resolved k-taxon clade and give it an isolation stem t. The classical Kingman tail is at most 3(k−1)exp(−t)/(k+1), uniformly over prior clade histories. On successful collapse, the full unrooted gene tree is a common random grafting of the original quintet; failure is allowed arbitrary root-dependent laws. This gives the actual affinity comparison beta_full ≥ (1−failure) beta_core. Exact representative restriction gives the upper test. The sufficient condition t≥log(72/epsilon) yields the same sample order for every n=k+4, without a log n stem cost. The added observations are retained throughout the lower-bound proof.

The uniform tail coefficient is classical, credited to J. F. C. Kingman, *On the genealogy of large populations* (1982), [DOI 10.2307/3213548](https://doi.org/10.2307/3213548). It is not claimed as a new result. The source includes its recurrence-and-integral proof and explicit averaging over a finite distribution of entering lineage counts.

The upper test was further simplified to the sign of N6+N9−N5−N12. Its exact ternary law has affinity 1−2g_C and the same upper constant 108. The decision rule therefore needs no branch lengths and still works pointwise when the two roots have different unknown nuisance parameters. It is not claimed to be the exact minimax rule on the full observation.

Independent enumeration verified the conditional grafting law and representative marginal for eight positive-length six/seven-taxon candidate models, retaining all 105/945 complete gene-tree outcomes. Extra taxa strictly improved affinity in the examples, confirming why the explicit exception bound is necessary. The remaining uncertainty is mathematical generalization and formal compilation, not an assumed absence of added information.
