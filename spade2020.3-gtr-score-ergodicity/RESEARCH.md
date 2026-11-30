# Research and duplication audit

Audit date: 29 November 2026 (user-facing date). Repository baseline: `0960bcc7ac47dc7e28b8be676aaefecac5665507` (`origin/main` when the worktree was made).

## Catalogue target and decision

`questions.tsv` lists `spade2020.3`, in Bayesian inference, as the conjecture that the RWM sampler for branch lengths is geometrically ergodic under GTR. The location supplied by the catalogue is Section 5, page 2073, of David A. Spade's 2020 paper. Adjacent questions `.4` and `.6` ask about more general models, site dependence and GTR+I+Gamma.

The target was selected because it is older than recent Bayesian proposals, has an identifiable analytic bottleneck, and a uniform transition-score certificate extends to a broad family of rate mixtures. This directory addresses one question; the rate-mixture extensions are consequences, not separate duplicate question submissions.

## Repository search before claiming novelty

The root audit examined 309 fetched remote branch/PR refs and their question-directory names. No Spade question directory was present. This agent additionally ran `git grep` across all 309 refs for `spade2020` and `s00180-020-00969-1`, excluding the catalogue itself; there were no matches. GitHub PR and commit searches for `spade` returned no hits.

Semantic commit-history searches for `GTR`, `Spade`, and `geometric.*ergodic` did locate existing GTR work. These hits were inspected instead of being treated as unrelated merely because their directory names differed:

| Repository work inspected | Why it is distinct |
|---|---|
| Commit `d548a551`, `parametric-alignment/paper.tex` | Counts optimal alignment regions under reversible evolutionary scoring, including fixed rate laws. It does not study branch-length posterior scores or RWM convergence. |
| Commits `81477ca5` and `7dc527cd`, `F81Alignment/GTRSemigroup.lean` and related alignment files | Semigroup pair-probability bounds and a GTR alignment/topology counterexample; not a log-time derivative bound or Bayesian ergodicity question. |
| GTR+Gamma quartet/tripod identifiability commit titles (`d38ab80c`, `69784a7f`, `28d4ae7a`) | Identifiability questions rather than posterior-sampler ergodicity; the mathematical themes are recorded so the shared model name is not mistaken for an untouched model. |

No repository attempt on this catalogue question was found in the fetched refs and searches. This is a scoped search result, not proof that every unpublished or unreachable object has been examined. No prior GTR alignment code is imported by this package.

## Primary literature and source access

1. **Spade (2020)**, *Geometric ergodicity of a Metropolis-Hastings algorithm for Bayesian inference of phylogenetic branch lengths*, Computational Statistics 35, 2043–2076. [Publisher/DOI](https://doi.org/10.1007/s00180-020-00969-1), [publisher preview mirrored on ResearchGate](https://www.researchgate.net/publication/339888649_Geometric_ergodicity_of_a_Metropolis-Hastings_algorithm_for_Bayesian_inference_of_phylogenetic_branch_lengths). The publisher abstract/reference list and first-page preview were accessible. The full text, especially Section 5 and the exact prior/proposal assumptions, was not. Author/manuscript and institutional searches did not yield a retrievable full copy. **This access gap is why the catalogue status is Partial.** No exact source quotation beyond the catalogue's statement is used to manufacture missing assumptions.

2. **Spade, Herbei and Kubatko (2015)**, *Geometric ergodicity of a hybrid sampler for Bayesian inference of phylogenetic branch lengths*, Mathematical Biosciences 268, 9–21. [DOI](https://doi.org/10.1016/j.mbs.2015.07.002), [author-uploaded full text](https://www.researchgate.net/publication/280909487_Geometric_Ergodicity_of_a_Hybrid_Sampler_for_Bayesian_Inference_of_Phylogenetic_Branch_Lengths). Section 3 supplies the fixed-topology log-length parameterization and independent normal log-length priors. The discussion explicitly motivates extension to GTR and GTR+I+Gamma. Its hybrid/random-scan sampler is not identified with the 2020 full-update sampler. This is existing partial work, acknowledged in the paper and intended PR.

3. **Jarner and Hansen (2000)**, *Geometric ergodicity of Metropolis algorithms*, Stochastic Processes and their Applications 85, 341–361. [DOI](https://doi.org/10.1016/S0304-4149(99)00082-4), [publisher](https://www.sciencedirect.com/science/article/pii/S0304414999000824). Theorem 4.3 is the established RWM convergence result applied here. It is not claimed as new, re-proved in Lean, or hidden in a custom axiom.

4. **Johnson and Geyer**, *Variable transformation to obtain geometric ergodicity in the random-walk Metropolis algorithm*. [arXiv:1302.6741](https://arxiv.org/abs/1302.6741), [author-hosted PDF](https://www.stat.umn.edu/geyer/morph/VariableTransformation.pdf). Theorem 1, in the opening pages, explicitly restates Jarner–Hansen Theorem 4.3 for a positive continuously differentiable density, symmetric proposal density bounded away from zero near the origin, superexponential radial log-score, and regular contours. The transformation discussion explains preservation of geometric convergence under a bijection. This exact restatement was read, rather than guessing the proposal assumptions from an abstract.

5. **Norris (1997)**, *Markov Chains*, Chapter 2. [Author's book page](https://www.statslab.cam.ac.uk/~jrn10/Markov/), [Cambridge](https://www.cambridge.org/core/books/markov-chains/A3F966B10633A32C8F06F37158031739). Standard finite-state generator, stochastic matrix-exponential and derivative facts are used. The reset representation itself is derived explicitly in the draft from commuting matrices.

6. **Felsenstein (1981)**, *Evolutionary trees from DNA sequences: a maximum likelihood approach*, Journal of Molecular Evolution 17, 368–376. [DOI](https://doi.org/10.1007/BF01734359), [paper PDF](https://gen-files.princeton.edu/sysbio/Felsenstein81.pdf). Background for the finite latent-state product/sum form of the phylogenetic likelihood; no new pruning algorithm is claimed.

Searches used the exact 2020 title/DOI and combinations including `Spade GTR geometric ergodicity`, `phylogenetic likelihood bounded score`, `GTR branch lengths random walk Metropolis ergodicity`, the author's institutional/manuscript pages, and citations to the 2015/2020 work. Both search engines were used. A 2022 approximate-drift-coefficient item addresses a different computational problem. No later published proof of the exact GTR catalogue conjecture was located. The searches do not justify a categorical claim that no such result exists.

## What is established here

The key elementary certificate is `|t P'_ij(t)| <= B P_ij(t)`, with explicit `B = kappa/(lambda*pi_min)`. It follows from a positive reset part of the generator and uses the full derivative `P' = QP = exp(-lambda*t) Q exp(tR)`. The generator diagonal is retained through differences of stochastic entries. This avoids an incorrect argument that would simply differentiate the reset probability and omit the derivative of the residual semigroup.

This certificate, positive product/sum/integral closure, and elementary Gaussian geometry verify the analytic hypotheses of an already established RWM theorem. It yields a scoped GTR result and fixed rate-mixture extensions. It does not claim a new general Markov-chain convergence theorem. The result is qualitative geometric ergodicity, not a usable mixing-time bound.

## Open boundaries and stopping decision

The 2020 source assumptions must be checked before changing the catalogue status to Claimed or solved. The formal package covers the numbered deterministic certificates; it has not yet formalized the CTMC/model transport or Jarner–Hansen theorem. Joint parameter updates, other branch priors, sparse generators, topology moves, and arbitrary site dependence are not settled. Pursuing those would be a separate research effort. This explicit partial result was packaged rather than allowing the source-access problem to consume further throughput.
