# Research and source log

## Question selection

The initial assignment was `lemmon2002.1`, maximum average likelihood on one fixed tree. In that question, “average” is the sum over ancestral states in the small-ML objective; it is not Bayesian integration over branch lengths. The question overlaps the later small-ML approximation/complexity literature, including [Foroughmand-Araabi and Goliaei, arXiv:2611.15784](https://arxiv.org/abs/2611.15784). It was parked after the objective was clarified. No new result for `.1` is claimed.

`lemmon2002.2` was selected instead: the original source explicitly asks about a posterior limit as the number of metaGA populations grows, and the 2010 follow-up retains the theoretical issue. The parent agent inspected the main repository, existing question directories, branches, and PR descriptions and found no previous attempt for this question. That is a repository-history exclusion, not a claim that no researcher has ever examined metaGA support.

## Primary sources and their roles

| Source | Location | Role |
| --- | --- | --- |
| [Lemmon and Milinkovitch (2002), PNAS](https://doi.org/10.1073/pnas.162224399) | pp. 10516–10521; posterior question p. 10521, stopping discussion p. 10519 | Original question and algorithm family |
| [2002 supplementary material](https://previouslife.lanevol.org/LANE/publications_files/Lemmon_Milinkovith_PNAS_2002_SuppMat.pdf) | pp. 1–2: improve selection and unmutated elite; pp. 3–4: operators and initialization | Exact two-individual reduction; excludes the mistaken two-mutable-copy interpretation |
| [Helaers and Milinkovitch (2010), MetaPIGA v2.0](https://doi.org/10.1186/1471-2105-11-379) | Consensus-pruning and support discussion | Later statement of the issue and probability-CP mechanism |
| [Brauer et al. (2002)](https://doi.org/10.1093/oxfordjournals.molbev.a003994) | Genetic Algorithms and Parallel Processing in Maximum-Likelihood Phylogeny Inference | Credits the earlier distinction between GA output and posterior samples |
| [Simmons, Pickett and Miya (2004)](https://doi.org/10.1093/molbev/msh014) | How Meaningful Are Bayesian Support Values? | Credits prior support-calibration concerns including metaGA |

The claimed contribution is the exact finite-population absorption law for the specified CP regime, paired with a genuine five-edge prior-integrated JC posterior and quantitative error bounds. Generic optimizer/sampler warnings and elementary finite-chain absorption arguments are not claimed as new general principles. The literature search does not establish exhaustive novelty.

## Established results

1. A one-site quartet yields an explicit, strict likelihood gap for every equal positive fidelity below one.
2. Improve selection with two individuals retains one unmutated elite and one mutable copy. Only a wrong-to-correct NNI can improve, producing the exact generation kernel in the paper.
3. Both wrong unanimous states preserve their initial masses; all mixed mass vanishes geometrically. This yields the complete terminal law for arbitrary independent initial best-label probabilities.
4. Five nested uniform-prior integrals equal pruning at the edge means. This is proved for arbitrary nonempty intervals and instantiated at `[0,1]`.
5. The exact integrated posterior is `(31,11,11)/53`; the terminal-law error tends to `22/53`, increases with population count under the specified random initialization, and approaches the sharp boundary `2/3` under proper box priors.

## Boundaries and remaining work

The regime is mathematical, not a software execution. The supplement explicitly permits arbitrary initial internal lengths, while its pendant initialization interface is less explicit. The paper therefore states the equal-edge initialization and makes no released-program preset claim. Probability CP uses a fixed generation horizon followed by a limit; no unproved equivalence to its adaptive stopping settings is used.

The following remain open in this package: heterogeneous starting branches; positive branch-length mutation; profiled branch optimization during search; alternative selection rules; correlated protection coins; adaptive early stopping; and extension of the exact law beyond quartets. A robustness route based on uniform separation of all good and bad scores was considered but not developed into a theorem. No claim from that route is used in the paper. Likewise, generic replication obstructions and a corrected Metropolis rule were considered and set aside to preserve focus on the source's actual consensus mechanism.

The supplied Lean source is a draft. Compilation, runtime axiom auditing, Comparator/NanoDa validation, external mathematical review, and actual Palomar submission remain outstanding by design.
