# Source and novelty audit

Audit date: 2026-11-29 (America/Chicago). Search absence is not an exhaustive novelty guarantee.

## Original question

- Catalogue ID: `feragen2013.3`; unchanged source snapshot in `source-question.json`.
- Feragen, Owen, Petersen, Wille, Thomsen, Dirksen and de Bruijne, *Tree-space statistics and approximations for large-scale analysis of anatomical trees*, IPMI 2013, LNCS 7917, 74–85. DOI: https://doi.org/10.1007/978-3-642-38868-2_7.
- Section 2: generalized BHV space with vector edge attributes, dimension 15 per edge in the airway application. It is not generally a metric tree.
- Section 3.4, equation (5): maximize projected mean separation squared divided by the sum of **unnormalized** class scatters. Equation (6) restricts endpoints to a dataset. The printed final `argmin` in Algorithm 2 conflicts with its defining `argmax` equation; this work follows equation (5).
- Section 5: asks for exact algorithms including PCA and LDA. This package addresses the joint exact-algorithm request through a global reduction for both objectives, with a tractable metric-tree LDA specialization.
- The source's note following equation (6) already discusses maximal data piling. That phenomenon is not claimed as newly discovered here.

Official author manuscript link: https://researchprofiles.ku.dk/files/131242234/feragen_owen_ipmi_2013.pdf, linked from https://researchprofiles.ku.dk/en/publications/tree-space-statistics-and-approximations-for-large-scale-analysis/. Direct PDF retrieval returned HTTP 403 in this session. Full author-uploaded article text was read through https://www.academia.edu/128738502/Tree_Space_Statistics_and_Approximations_for_Large_Scale_Analysis_of_Anatomical_Trees and https://www.researchgate.net/publication/261253166_Tree-Space_Statistics_and_Approximations_for_Large-Scale_Analysis_of_Anatomical_Trees.

## Credited background

- Ahn–Marron, *The maximal data piling direction for discrimination*, Biometrika 97 (2010), 254–259: https://doi.org/10.1093/biomet/asp084. Known zero-within-class-scatter discriminant behavior.
- Frank–Wolfe, *An algorithm for quadratic programming*, Naval Research Logistics Quarterly 3 (1956), 95–110: https://doi.org/10.1002/nav.3800030109. Quadratic attainment on a nonempty polyhedron when bounded below.
- Martinez-Legaz–Noll–Sosa, *Minimization of quadratic functions on convex sets without asymptotes*: https://www.math.univ-toulouse.fr/~noll/PAPERS/frank_and_wolfe.pdf. Author-hosted statement of the classical attainment theorem.
- CGAL exact convex quadratic-program solver: https://doc.cgal.org/latest/QP_solver/index.html. Rational optimum/witness outputs and independently checkable certificates are existing technology.
- Charnes–Cooper, *Programming with linear fractional functionals* (1962): https://doi.org/10.1002/nav.3800090303. Normalization/homogenization is an established fractional-optimization technique; our squared-numerator reduction is not presented as inventing that general idea.

## Targeted literature searches

Queries included `tree space discriminant exact geodesic`, `Fisher geodesic segment algorithm tree`, `linear discriminant metric tree`, `Fisher ratio convex hull bound`, `Fisher criterion ranges overlap`, and `tree linear discriminant analysis convex hulls`. Searches found the original objective, subsequent geometric overviews, existing exact QP methods, and data-complexity papers using Fisher and overlap measures. No source was located that supplies this exact continuous-endpoint metric-tree reduction or this particular hull/score dichotomy. This remains provisional novelty, not evidence of universal absence.

## Repository exclusion

The coordinating audit checked main commit `0960bcc`, all 308 remote refs, and PR searches in all states. No prior `feragen2013.3` question directory or PR was found. PR #246 concerns `feragen2013.2` (PC1 on two-dimensional open books), a distinct catalogue question that was excluded as prior repository work. The global PCA theorem here belongs to `feragen2013.3`'s joint exact-algorithm request and credits that related result. PR #77 already addresses `nye2017.7`, so that initial candidate was discarded. The broader PCA audit is in `SELECTION.md`.

## Global continuation audit. 2026-11-29 (America/Chicago)

The user requested continuing toward a full answer. The continuation retains the same question directory and PR #371. Both search engines were used for `BHV semialgebraic`, `orthant spaces semialgebraic`, `tree space quantifier elimination`, `principal geodesic quantifier elimination`, `tree-space exact discriminant`, `geodesic Fisher nonattainment`, `linear discriminant tree space attain`, and related global-algorithm searches. No prior source was found supplying the global PCA/LDA reduction or the finite-unattained example proved here. This is targeted negative evidence, not exhaustive priority certification.

Primary sources checked:

- Feragen et al., Section 2: the space is explicitly the union of coordinate subspaces with vector attributes on compatible splits, with the induced Euclidean path metric. Thus the global polynomial-cell model includes the original fifteen-dimensional edge attributes, without replacing them by scalar lengths. The original equation (2) PCA and equation (5) LDA objectives remain the targets.
- Billera–Holmes–Vogtmann (2001), *Geometry of the Space of Phylogenetic Trees*: https://doi.org/10.1006/aama.2001.0759; author copy https://pi.math.cornell.edu/~billera/papers/treespace.pdf. Source geometry and the small tree-space structure; the full four-taxon product statement includes pendant lengths explicitly.
- Owen–Provan (2011), *A Fast Algorithm for Computing Geodesic Distances in Tree Space*: https://arxiv.org/abs/0907.3942. Exact pairwise geodesic computation is existing work; it does not alone solve global statistical endpoint optimization.
- Lin–Sturmfels–Tang–Yoshida (2017), *Convexity in Tree Spaces*: https://arxiv.org/abs/1510.08797, especially Example 12, explicitly uses quantifier elimination to verify geodesic convexity. No claim is made that QE is new to tree-space. Orthant-space algorithm background: https://polytopes.net/computations/treespaces/Appendix_treespace.pdf.
- Basu, *Algorithms in Real Algebraic Geometry: A Survey*, Theorem 2.27: https://www.math.purdue.edu/~sbasu/raag_survey2011_final-sep4-2014.pdf. The theorem's fixed-block elimination bounds justify the stated `2^(L^O(1))` explicit-input complexity; its coefficient-size bounds are included. This is a classical dependency, not a new algorithmic theorem about QE.
- Basu–Pollack–Roy, *Algorithms in Real Algebraic Geometry*, second edition (2006): https://doi.org/10.1007/3-540-33099-2. Effective quantifier elimination, semialgebraic descriptions, and exact algebraic sample points.
- Sommer–Lauze–Nielsen, *Optimization over Geodesics for Exact Principal Geodesic Analysis*: https://arxiv.org/abs/1008.1902. The paper develops numerical nonlinear manifold optimization. Its use of “exact” contrasts with tangent-space linearization and is not a global algebraic decidability theorem for BHV space.
- Feragen–Nye, *Statistics on Stratified Spaces*, author manuscript (2019), Section 1.3.2: https://www2.compute.dtu.dk/~afhar/papers/strat_stat.pdf. Describes the source dataset-restricted endpoint method and later stochastic endpoint optimization.
- Official Redlog documentation: https://www.redlog.eu/documentation/service.php?key=rlqe. Its CAD fallback must remain enabled for complete nonlinear elimination. Wolfram's official polynomial elimination interface: https://reference.wolfram.com/language/ref/Reduce.html.

## Revised exact scope

The global reduction settles exact algorithm existence for the prescribed segment PCA and strict segment-LDA objectives on the source finite polyhedral CAT(0) space with algebraic input. It computes the supremum and decides attainment instead of incorrectly assuming an LDA argmax exists. The explicit nonattainment example is global in full scalar four-taxon BHV with pendant coordinates; an embedding alone is **not** used to infer nonattainment in the fixed twenty-leaf anatomical application. Practical scaling, sharper complexity, broader statistical modelling choices, complete formalization and kernel verification remain open. The package retains Partial status for the broader catalogue request.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.
