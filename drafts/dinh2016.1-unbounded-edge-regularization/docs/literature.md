# Literature and scope audit

Question: **dinh2016.1**. Source review date: 29 November 2026.

**Question status: Claimed.** The specific upper-cap-removal request is covered
in the original fixed-model setting. The classification is separate from the
uncompiled proof status and does not extend to the original paper's entire
adaptive-rate programme.

## Original question

Dinh, Ho, Suchard and Matsen, *Consistency and convergence rate of phylogenetic inference via regularization*, Annals of Statistics 46 (2018), 1481–1512, DOI [10.1214/17-AOS1592](https://doi.org/10.1214/17-AOS1592), [primary full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC6191858/).

The continuation review also used the [author-hosted final paper](https://matsen.fredhutch.org/papers/Dinh2018-xe.pdf),
checking Section 2.2 for the branch-score/BHV coordinate inequality, Section
5.1 for the original regularization schedule, and Section 8 for the exact
upper-cap question. The added observable coordinate cap permits an arbitrary
guide and compares with any feasible reference tree.

Section 8 asks to remove the known upper branch bound by extending Lemma 4.3 and using the regularizer's implicit constraints. Assumption 2.2 retains a known positive pendant lower bound. Lemmas 4.2–4.3 use a bounded length cube. Theorem 5.1 then localizes through regularization. The discussion of the phylogenetic orange correctly excludes a uniform inverse likelihood-to-BHV bound when true and candidate diameters both diverge.

## Relevant later work

- Zhang, Dinh and Matsen, *Nonbifurcating phylogenetic tree inference via the adaptive LASSO*, JASA 116(534) (2021), 858–873, DOI [10.1080/01621459.2020.1778481](https://doi.org/10.1080/01621459.2020.1778481), [primary author manuscript](https://pmc.ncbi.nlm.nih.gov/articles/PMC8300927/). Its model setup explicitly retains an upper branch bound for mathematical convenience.
- Kirichenko, Kelly and Koskela, *Asymptotic guarantees for Bayesian phylogenetic tree reconstruction*, JASA 120(551) (2025), 1569–1579, DOI [10.1080/01621459.2025.2485359](https://doi.org/10.1080/01621459.2025.2485359), [arXiv](https://arxiv.org/abs/2508.00995). This proves posterior consistency without branch bounds using sieves and supplies rates. It is a significant prior result and prevents any claim that unbounded-branch consistency in general is new. The regularized frequentist likelihood estimator, retained pendant floor and polynomial likelihood entropy distinguish the present result.

Targeted primary-source searches for the original title, unbounded edges, upper branch bounds, regularization and Lemma 4.3 did not locate a prior statement of the submitted transition-matrix net theorem for the regularized estimator. This is a bounded literature audit, not a guarantee of exhaustive novelty. The root agent separately checked all 213 available PR titles/bodies and found no exact question-ID match.

## What is established

1. Every fixed finite-state stochastic semigroup with positive transition entries at the known pendant minimum admits a global pendant-entry floor, independent of all upper edge lengths.
2. Literal Markov pruning gives bounded log scores and a matrix-coordinate Lipschitz estimate.
3. Selecting actual parameters in occupied matrix-grid cells gives a finite net and an explicit global concentration bound. The likelihood entropy remains polynomial in taxa for fixed state count and pendant floor.
4. Compact penalty sublevels imply existence, observed-objective localization, a bounded-search certificate, an explicit cap on each branch coordinate, and consistency for approximate minima. Convexity is unnecessary for these conclusions. The guide need not itself be feasible.
5. The equal-input subclass admits a sharper fidelity-coordinate net.

## What remains open here

- Remove the positive pendant lower bound while retaining the same global bounded-log-score method. The present proof needs that floor.
- Establish optimized explicit BHV inverse constants and all adaptive-fast-convergence conclusions on the enlarged domain. The supplied parameter rate is conditional on a stated inverse inequality.
- Give an efficient globally certified likelihood optimization algorithm. The observed radius only bounds the region containing approximate global minima.
- Complete Lean elaboration, kernel auditing, Comparator and NanoDa checks. No such execution was performed.

Classical inputs: Billera–Holmes–Vogtmann (2001), DOI [10.1006/aama.2001.0759](https://doi.org/10.1006/aama.2001.0759); Semple and Steel, *Phylogenetics* (2003); Norris, *Markov Chains* (1997). The paper and theorem map list precisely where these inputs enter.
