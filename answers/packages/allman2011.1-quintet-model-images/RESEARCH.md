# Prior-work audit and scope

Audit performed on 2026-11-30 UTC; paper display date is 2026-11-29. Catalogue ID: **allman2011.1**. Family: **Gene-tree discordance and limits of species-tree inference**.

## Original problem and existing answers

[Allman, Degnan and Rhodes (2011)](https://doi.org/10.1007/s00285-010-0355-7), *Identifying the rooted species tree from the distribution of unrooted gene trees under the coalescent*, J. Math. Biol. 62, 833–862, Discussion p.853, asks for understanding of nonlinear invariants beyond the linear invariants. The catalogue already marks the question **partial**. This package preserves that status.

The original paper's Table 5, Appendix B and Proposition 8 supply the topology indexing, scalar probability laws and positive-parameter inverses used here. These results are credited, not claimed as new. [Primary full text](https://www.cs.uaf.edu/~jrhodes/papers/STfromUnrootedGTs.pdf).

[Allman, Degnan and Rhodes (2018)](https://doi.org/10.1007/s11538-017-0363-5), *Split probabilities and species tree inference under the multispecies coalescent model*, Bull. Math. Biol. 80, 64–103, §4 Examples 1–4, computes five-taxon split-probability Gröbner bases. Its observations concern split marginals rather than the full fifteen-cell distribution. It does not provide the physical-image tests here. [Primary full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC5766424/).

[Cummings, Curiel, Currie, Kagy, Ranasinghe and Rhodes (2026)](https://arxiv.org/abs/2608.03544), *Identifiability of phylogenetic networks and quintet concordance factors*, already computes full tree quintet ideals. We inspected §2.4, Example 2.1, §§4.1–4.3, §5 and its [Example 2.1 implementation](https://github.com/jcu237/SymbolicCoalescentModel/blob/main/exa2_1.m2). The work studies complex algebraic closures and explicitly identifies stochastic-image inequalities as remaining work. Proposition 4.1 establishes cherry-blob image equivalences, but not these tree membership conditions or endpoint fibres. The primary [author-posted full text](https://www.researchgate.net/publication/411304767_Identifiability_of_phylogenetic_networks_and_quintet_concordance_factors) was read because the arXiv retrieval endpoint failed.

[Tabatabaee, Sarker and Warnow (2022)](https://doi.org/10.1093/bioinformatics/btac224), *Quintet Rooting*, and [Tabatabaee, Roch and Warnow (2023)](https://doi.org/10.1007/978-3-031-29119-7_3), *Statistically consistent rooting of species trees under the multispecies coalescent model*, use probability constraints for rooting. They do not give necessary-and-sufficient full-distribution membership on all three parameter domains. We do not claim an improved statistical rooting method or empirical goodness-of-fit calibration.

## Repository exclusion audit

Before implementation, we examined the live repository, all-state pull requests, remote branches, and their histories for the question ID and for related quintet, invariant, rooting, split and semialgebraic work. The refreshed inventory contained 369 distinct pull requests and 401 GitHub branch names. A literal-ID scan across 405 locally fetched remote refs in `.md`, `.tex`, `.lean` and `.yaml` sources found no prior `allman2011.1` hit; the exact ref list and zero-hit result are in [repository-ref-audit.json](checks/repository-ref-audit.json). An exact all-state GitHub PR search was repeated during final packaging and again found no hit. A separate all-reachable commit-subject inventory covers 972 commits, and targeted exact question-path history finds only our own initial checkpoint. See [history-audit.json](checks/history-audit.json). This repository is a partial clone: the broader all-path scan timed out after 25 seconds and a historical diff-content scan was stopped when it stalled, so neither broader historical-path nor complete historical-content review is claimed. Deleted or inaccessible private work cannot be ruled out by this audit.

Relevant existing work was read rather than excluded only by ID:

| Prior PR | Scope | Why this package is distinct |
| --- | --- | --- |
| [#88](https://github.com/vltanh/phylogenetics-open-questions/pull/88), `allman2018-star.1` | USTAR metric/split-marginal inversion | Different observation map; not full fifteen-cell stochastic-image membership |
| [#146](https://github.com/vltanh/phylogenetics-open-questions/pull/146), `allman2011.2` | Root inference sample bounds | Statistical sample size rather than nonlinear image/fibres |
| [#166](https://github.com/vltanh/phylogenetics-open-questions/pull/166), `quintetrooting.1` | Rooting score consistency/inconsistency | Order-based scoring rather than exact model image |
| [#249](https://github.com/vltanh/phylogenetics-open-questions/pull/249), `qr-star.6` | Nonlinear max-margin score | Nonlinear scoring of linear constraints, not the polynomial image |
| [#359](https://github.com/vltanh/phylogenetics-open-questions/pull/359), `allman2011-clades.5` | Sparse clade reconstruction | Different data and question |

Related identifiability/anomaly PRs #39, #35 and #46 were also checked. The completed commit-subject audit additionally identified #125 (linear clade invariants), #252 (sequence-site flattening ranks) and #273 (scaled geometric reconciliation); their PR bodies confirm distinct observations and objectives. Our earlier results #301, #305 and #319 concern population-size large deviations, collapsed allele-tree inversion and coalescent-history growth, respectively, and are not reused as a new question.

## Selection and contribution

The five-taxon tree subclass is longstanding, completely parameterized in the original paper, and admits an exact conclusion instead of another necessary invariant. The contribution is the complete semialgebraic physical image, constructive converse, all fixed-shape boundary fibres, and a rational certificate-producing implementation. In affine coordinates, the nonlinear equations encode products of coalescent survival factors; the inequalities enforce actual branch domains. No claim that a newly displayed polynomial generates an unknown ideal is needed.

The independent Kingman oracle computes gene-tree probabilities by ordered merger histories and finite-edge holding-time weights. It does not call the published closed-form map and so checks the transcription/model bridge independently.

The discovery pass also considered `degnan2013.4`; ADR2018 Propositions 2–3 already supply the exact five-taxon greedy-consensus inequality, so that candidate was rejected. The broad arbitrary-taxon problem and network stochastic images remain open here. Novelty is a documented search conclusion, subject to specialist review.
