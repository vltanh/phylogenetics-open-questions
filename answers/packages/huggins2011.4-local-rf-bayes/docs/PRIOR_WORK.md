# Source and novelty check

Question `huggins2011.4` asks for a local, ceiling-truncated RF Bayes estimator. In the discussion on page 538, Huggins et al. propose the capped loss and interpret it as smoothing the likelihood locally. For a weighted posterior, minimizing the loss is equivalent to maximizing the posterior mass weighted by `(K - d_RF(T, U))_+`. A posterior mode agrees with an ML tree under a uniform prior. Their ordinary RF Bayes estimator permits unresolved consensus trees. Their binary NNI heuristic addresses a separate computation. [Published paper](https://doi.org/10.1093/sysbio/syr021) · [Authors’ preprint](https://arxiv.org/abs/0911.0645)

The ordinary RF majority-median theorem is existing work, including [Holder, Sukumaran, and Lewis (2008)](https://doi.org/10.1080/10635150802422308) and the source's own consensus section. The manuscript does not claim that theorem or the elementary minimum-over-retained-subsets identity as independently novel. It develops their joint consequences into a complete optimizer classification, a support-clique restriction, an observed-split radius theorem, and exact algorithms with complete ties and cap paths.

Repository exclusions checked on 29 November 2026:

- [PR 14](https://github.com/vltanh/phylogenetics-open-questions/pull/14), `huggins2011.1`, is the squared path-distance unresolved-estimator problem.
- [PR 26](https://github.com/vltanh/phylogenetics-open-questions/pull/26), `holder2008.1`, is the asymmetric per-branch-loss threshold/hardness problem.
- [PR 60](https://github.com/vltanh/phylogenetics-open-questions/pull/60), `mossel2005.1`/`mossel2006.4`, is an MC3 mixing barrier.

Targeted public searches included “truncated Robinson Foulds Bayes”, “truncated RF trees estimator”, “phylogenetic trimmed median consensus”, and “local Bayes estimators Huggins”. They did not reveal a primary-source treatment of the exact clique-retained characterization. Search coverage is incomplete and the result is a research claim awaiting specialist novelty review.

No attempt was made to rework the other three excluded questions. Binary-output hardness and a general polynomial algorithm were not pursued because they would materially expand the task; the exact algorithm and all-optimizer characterization already settle the finite capped-loss decision problem in the source's full tree action space.
