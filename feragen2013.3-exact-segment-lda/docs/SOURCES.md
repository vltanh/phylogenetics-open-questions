# Source and novelty audit

Audit date: 2026-11-29 (America/Chicago). Search absence is not an exhaustive novelty guarantee.

## Original question

- Catalogue ID: `feragen2013.3`; unchanged source snapshot in `source-question.json`.
- Feragen, Owen, Petersen, Wille, Thomsen, Dirksen and de Bruijne, *Tree-space statistics and approximations for large-scale analysis of anatomical trees*, IPMI 2013, LNCS 7917, 74–85. DOI: https://doi.org/10.1007/978-3-642-38868-2_7.
- Section 2: generalized BHV space with vector edge attributes, dimension 15 per edge in the airway application. It is not generally a metric tree.
- Section 3.4, equation (5): maximize projected mean separation squared divided by the sum of **unnormalized** class scatters. Equation (6) restricts endpoints to a dataset. The printed final `argmin` in Algorithm 2 conflicts with its defining `argmax` equation; this work follows equation (5).
- Section 5: asks for exact algorithms including PCA and LDA. This package addresses LDA only.
- The source's note following equation (6) already discusses maximal data piling. That phenomenon is not claimed as newly discovered here.

Official author manuscript link: https://researchprofiles.ku.dk/files/131242234/feragen_owen_ipmi_2013.pdf, linked from https://researchprofiles.ku.dk/en/publications/tree-space-statistics-and-approximations-for-large-scale-analysis/. Direct PDF retrieval returned HTTP 403 in this session. Full author-uploaded article text was read through https://www.academia.edu/128738502/Tree_Space_Statistics_and_Approximations_for_Large_Scale_Analysis_of_Anatomical_Trees and https://www.researchgate.net/publication/261253166_Tree-Space_Statistics_and_Approximations_for_Large-Scale_Analysis_of_Anatomical_Trees. Both the working and coordinating agents checked the original objective.

## Credited background

- Ahn–Marron, *The maximal data piling direction for discrimination*, Biometrika 97 (2010), 254–259: https://doi.org/10.1093/biomet/asp084. Known zero-within-class-scatter discriminant behavior.
- Frank–Wolfe, *An algorithm for quadratic programming*, Naval Research Logistics Quarterly 3 (1956), 95–110: https://doi.org/10.1002/nav.3800030109. Quadratic attainment on a nonempty polyhedron when bounded below.
- Martinez-Legaz–Noll–Sosa, *Minimization of quadratic functions on convex sets without asymptotes*: https://www.math.univ-toulouse.fr/~noll/PAPERS/frank_and_wolfe.pdf. Author-hosted statement of the classical attainment theorem.
- CGAL exact convex quadratic-program solver: https://doc.cgal.org/latest/QP_solver/index.html. Rational optimum/witness outputs and independently checkable certificates are existing technology.
- Charnes–Cooper, *Programming with linear fractional functionals* (1962): https://doi.org/10.1002/nav.3800090303. Normalization/homogenization is an established fractional-optimization technique; our squared-numerator reduction is not presented as inventing that general idea.

## Targeted literature searches

Queries included `tree space discriminant exact geodesic`, `Fisher geodesic segment algorithm tree`, `linear discriminant metric tree`, `Fisher ratio convex hull bound`, `Fisher criterion ranges overlap`, and `tree linear discriminant analysis convex hulls`. Searches found the original objective, subsequent geometric overviews, existing exact QP methods, and data-complexity papers using Fisher and overlap measures. No source was located that supplies this exact continuous-endpoint metric-tree reduction or this particular hull/score dichotomy. This remains provisional novelty, not evidence of universal absence.

## Repository exclusion

The coordinating audit checked main commit `0960bcc`, all 308 remote refs, and PR searches in all states. No prior `feragen2013.3` question directory or PR was found. PR #246 concerns `feragen2013.2` (PC1 on two-dimensional open books), a distinct objective and question; it is credited and not extended here. PR #77 already addresses `nye2017.7`, so that initial candidate was discarded. The broader PCA audit is in `SELECTION.md`.

## Remaining original scope

This is not a full solution to exact unrestricted anatomical-tree-space statistics. It gives a global metric-tree subclass result and an exact refinement for finite carrier libraries whenever rational projections are supplied. General carrier selection, exact projection arithmetic in the higher-dimensional source space, practical scaling and full formal verification remain open here.
