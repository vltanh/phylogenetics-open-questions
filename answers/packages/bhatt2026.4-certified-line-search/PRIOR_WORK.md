# Primary-source and overlap audit

Audit date: 29 November 2026. Source row: `source-question.tsv`.

## Original question

Bhatt, Sabol, Dey, Penn, Duchene and Yoshida, *Phylogenetics in a Warm Place:
Computational Aspects of the Tropical Grassmannian*, Bulletin of Mathematical Biology
88, 219 (2026), [DOI](https://doi.org/10.1007/s11538-026-01773-6).
Section 4 asks for tropical optimization techniques in inference. Section 3 supplies the
specific proportional least-squares loss and a tropical-segment sampling heuristic.
The paper expressly acknowledges that its acceptance procedure is not exact
Metropolis–Hastings. This package concerns deterministic optimization and makes no
posterior-distribution claim.

## Existing results that are credited

1. Golub–Pereyra (1973), *The Differentiation of Pseudo-Inverses and Nonlinear Least
   Squares Problems Whose Variables Separate*, SIAM Journal on Numerical Analysis 10,
   413–432, [DOI](https://doi.org/10.1137/0710036). Eliminating the linear scale parameter
   is classical variable projection; that principle is not new.
2. Talbut–Monod (2025), *Tropical gradient descent*, Journal of Global Optimization 93,
   413–449, [DOI](https://doi.org/10.1007/s10898-025-01533-1). Provides tropical descent
   and convergence results for tropical statistical losses. The profiled Euclidean
   objective considered here is not translation-invariant and is not covered merely
   by calling it a tropical location loss.
3. Ferry, Lin, Améndola, Monod and Yoshida (2026), *Tropical Fréchet means: a polyhedral
   approach to exact optimization*, Journal of Symbolic Computation 137, 102572,
   [DOI](https://doi.org/10.1016/j.jsc.2026.102572). Exact symbolic optimization for sums
   of squared tropical distances. Its loss and polytope assertions are not ours.
4. Křivánek–Morávek (1986), *NP-hard problems in hierarchical-tree clustering*, Acta
   Informatica 23, 311–323, [DOI](https://doi.org/10.1007/BF00289116), and
   [Chierchia–Perret (2019), Ultrametric Fitting by Gradient Descent](https://proceedings.neurips.cc/paper/2019/file/b865367fc4c0845c0682bd466e6ebf4c-Paper.pdf).
   Global least-squares ultrametric fitting and its difficulty are established prior
   work. Since the ultrametric cone is closed under positive scaling, profiling that
   scale does not create an easier globally unrestricted fitting problem.
5. Standard tropical-segment breakpoints and ultrametric max-plus closure are reviewed
   in the original source. These facts are used and proved for the coordinates here,
   not presented as discoveries.

## Searches and scope

Both search engines were used with combinations of `tropical line search least squares`,
`tropical proportional alignment`, `tropical scaled least-squares`, `tropical segment
quadratic optimization`, and exact/gradient ultrametric fitting terms. Primary publisher
articles and the NeurIPS proceedings were inspected. No prior result specifically giving
this proportional-loss tropical-segment sweep and whole-interval certificates was found.
Absence from these searches is not proof of novelty.

The complete repository audit is separate. The existing PR 41 on `leclerc1995.5` studies
an ultrametric-fitting reduction and is not reworked. Existing tropical packages on
Fermat–Weber points, PCA, Stiefel regression, topology closure, calibration and sticky
means are likewise excluded. No catalogue row or earlier result is overwritten.

**Status: Partial.** This is a practical exact move optimizer, not a solution of every
inference problem envisaged by the source authors. No broad hardness theorem is claimed
as a new contribution.
