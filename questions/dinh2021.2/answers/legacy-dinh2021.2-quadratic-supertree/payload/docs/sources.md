# Repository and primary-literature audit

Audit performed 2026-11-29, before implementing this result, with a final exact-ID check before packaging. Scope: catalogue family **Supertrees and tree merging**, question **`dinh2021.2`**. A negative search is evidence for choosing a problem, not a guarantee of publication priority.

## Selection and repository history

The catalogue asks to sharpen the polynomial convergence power in Dinh and Ho's maximum-likelihood supertree analysis, and points to Section 6, pages 8865–8866. `dinh2021.1`, which instead asks for additional practical error models, was not treated as a solved question by this work.

The repository audit used main at `0960bcc7` and the fetched remote branch/history inventory, together with the complete 286-PR inventory available at the start of the work. The checks searched exact IDs, directory names, titles, and relevant semantic descriptions including maximum-likelihood supertrees, convergence, exponential errors, statistical consistency, MRP, and Bayesian amalgamation. The exact `dinh2021.2` question and this effective-coverage result were not found in those prior attempts. A final exact-ID check preceded packaging.

The following related work was explicitly read and excluded from the new scope:

| Repository item | What it addresses | Why it is separate |
|---|---|---|
| `steel2008.2-mrp-rf-no-uniform-threshold`, branch `research/species-tree-round3-20261129` | No taxon-uniform fixed concentration threshold for MRP consistency under the RF-error model | A discrete parsimony inconsistency/threshold problem. The present work concerns convergence rates of the continuous metric likelihood estimator. |
| [PR 112](https://github.com/vltanh/phylogenetics-open-questions/pull/112), `huelsenbeck2001.4-exact-posterior-amalgamation`, branch `research/bayes-huelsenbeck2001-amalgamation` | Exact common-core Bayesian amalgamation on sunflower leaf overlaps | Posterior reconstruction and common-core factorization, rather than frequentist MLE information and coverage rates. No theorem or code from it is reused. |

Other screened candidates included `steel2008.1`, `dinh2021.1`, and `karcher2024.1`–`.3`. The rate question was selected because the original paper identifies a specific nonsharp exponent, and the exponential likelihood structure permits a precise, potentially substantial replacement. This package modifies one new question directory only.

## Original question and geometric sources

1. **Vu Dinh and Lam Si Tung Ho (2021).** *Convergence of maximum likelihood supertree reconstruction*. AIMS Mathematics 6, 8854–8867. [DOI 10.3934/math.2021513](https://doi.org/10.3934/math.2021513), [publisher PDF](https://www.aimspress.com/aimspress-data/math/2021/8/PDF/math-06-08-513.pdf).

   The model section defines metric-tree observations, leaf-set restrictions and the normalized exponential error family. Theorem 2 gives the slower rate with exponent `m = 4 max |L_i| − 4` and coverage exponent above one half; the discussion says the geometric exponent is not sharp. The restricted true trees are resolved, with positive branch lengths. This package answers that rate question for this exponential family under explicitly specified observation caps. It does not claim the same rate for all the source's more general identifiable models. The manuscript also makes the cap convention explicit because restricted branches can be sums of original branches.

2. **Mike Steel and Alexei Rodrigo (2008).** *Maximum likelihood supertrees*. Systematic Biology 57, 243–250. [DOI 10.1080/10635150802033014](https://doi.org/10.1080/10635150802033014), [author PDF](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/mlsuper.pdf).

   Foundational maximum-likelihood supertree error model and consistency framework. Its topological formulation does not supply the continuous branch-length convergence rate proved here.

3. **Vu Dinh, Lam Si Tung Ho, Marc A. Suchard and Frederick A. Matsen IV (2018).** *Consistency and convergence rate of phylogenetic inference via regularization*. Annals of Statistics 46, 1481–1512. [DOI 10.1214/17-AOS1592](https://doi.org/10.1214/17-AOS1592), [author PDF](https://matsen.fredhutch.org/papers/Dinh2018-xe.pdf), [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC6191858/).

   Lemma 6.2 provides quantitative quartet separation near a positive-edge truth and a separated far regime. The local linear inequality is not asserted to hold globally without justification. Our paper combines the local statement with weighted-quartet identification and compactness to obtain a global constant for a fixed compact parameter space. The statistical model in this source is sequence likelihood with regularization, not the present mask-dependent exponential tree-error model.

4. **Louis J. Billera, Susan P. Holmes and Karen Vogtmann (2001).** *Geometry of the space of phylogenetic trees*. Advances in Applied Mathematics 27, 733–767. [DOI 10.1006/aama.2001.0759](https://doi.org/10.1006/aama.2001.0759).

   Background for Euclidean orthants and their metric gluing. The Lean draft works with a measurable orthant chart and explicit metric/volume identities; it does not reconstruct the graph quotient. Restriction Lipschitzness is justified in the paper from sums of disjoint edge-coordinate groups and path lengths.

## Closely related statistical literature screened

5. **Hatem Hajri, Ioana Ilea, Salem Said, Lionel Bombrun and Yannick Berthoumieu (2016).** *Riemannian Laplace distribution on the space of symmetric positive definite matrices*. Entropy 18, 98. [Primary article](https://www.mdpi.com/1099-4300/18/3/98), [DOI 10.3390/e18030098](https://doi.org/10.3390/e18030098).

   Metric exponential distributions and estimation on a homogeneous Riemannian space. Relevant precedent for the model family, but not a result for BHV singular orthants, varying taxon masks or quartet coverage. The present two-cap lower bound allows an arbitrary location-dependent normalizing log ratio.

6. **Yuki Takazawa and Tomonari Sei (2024).** *Maximum likelihood estimation of log-concave densities on tree space*. Statistics and Computing 34, 84. [Primary article / DOI 10.1007/s11222-024-10400-0](https://link.springer.com/article/10.1007/s11222-024-10400-0).

   Nonparametric density estimation on tree space, rather than estimation of a common supertree from known mask-dependent exponential likelihoods. It does not state the effective-quartet-coverage rate sought here.

7. **Georgios Aliatimis, Ruriko Yoshida, Burak Boyacı and James A. Grant (2024).** *Tropical logistic regression model on space of phylogenetic trees*. Bulletin of Mathematical Biology 86, 99. [Primary article / DOI 10.1007/s11538-024-01327-8](https://link.springer.com/article/10.1007/s11538-024-01327-8), [arXiv 2306.08796](https://arxiv.org/abs/2306.08796).

   Classification on tropical tree space. It is not a convergence-rate theorem for the continuous BHV supertree likelihood model.

8. **Tim van Erven and Peter Harremoës (2014).** *Rényi divergence and Kullback–Leibler divergence*. IEEE Transactions on Information Theory 60, 3797–3820. [DOI 10.1109/TIT.2014.2320500](https://doi.org/10.1109/TIT.2014.2320500), [primary preprint](https://arxiv.org/pdf/1206.2459).

   Theorem 28 supplies product additivity, specialized to KL; Theorem 31 records Pinsker. Their total-variation convention is twice the event-supremum convention used in this paper. Accordingly `KL ≤ 1/8` implies event-supremum total variation at most `1/4`. Those classical results are cited background for the lower-bound application, not new claims or formalized custom axioms.

The author publication lists [Dinh](https://vucdinh.github.io/research.html) and [Ho](https://sites.google.com/site/lamho86/publications) were checked for direct follow-up. The 2024 tree-space mutualization work associated with `karcher2024.*` was also screened while choosing among candidates: [DOI 10.1007/s11538-024-01338-5](https://link.springer.com/article/10.1007/s11538-024-01338-5).

## Search coverage and conclusion

Searches included the exact original title and DOI, the authors with “supertree convergence rate,” and combinations of “maximum likelihood supertree,” “sharp rate,” “Hellinger,” “quadratic information,” “exponential error,” “BHV Laplace distribution,” “tree space likelihood rate,” and “quartet coverage consistency.” Both search engines were used during the initial survey; primary publisher/author/preprint texts were used for substantive comparisons. Candidate-specific repository searches preceded the mathematical development.

No located source already proves the exact fixed-cap information argument and `sqrt(log k / m_k)` all-topology bound for this model. Standard ingredients are credited and the proposed contribution is narrow: sharpen the information exponent, use effective quartet coverage in the likelihood bound, and establish the matching effective-sample power with missing taxa. The result is **Partial**, because the logarithm, singular truths and other error families remain unresolved. Any subsequently found equivalent result should be reported in the PR and treated as prior literature, not suppressed.
