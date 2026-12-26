# Source and novelty audit

Audit refreshed: 30 November 2026. **Current result classification: Claimed.** The earlier book-only version was Partial; the current draft includes the general global formulation.

## Original problem and full-scope target

Catalogue `kupczok2008.2` asks for a closed formula **or a method avoiding a search over the whole tree space** for the median under geodesic distance. The source is Kupczok, von Haeseler and Klaere, *An Exact Algorithm for the Geodesic Distance Between Phylogenetic Trees*, Section 5, page 589, [DOI10.1089/cmb.2008.0068](https://doi.org/10.1089/cmb.2008.0068). The discussion was checked directly in the publisher PDF, p. 589; the earlier audit also used the author’s thesis reproduction, Chapter 2, through the [University of Vienna repository](https://utheses.univie.ac.at/detail/8903/).

The current claim answers the exact-method branch for arbitrary finite fixed-leaf-set BHV samples. It gives a polynomial-size global mixed-integer SOCP, without enumerating ambient orthants, and a finite exact real-algebraic solution procedure for rational input. This does not assert a radical formula or absence of combinatorial search inside the optimizer. The theoretical exact backend is distinguished from the implemented numerical candidate and exact threshold routines.

## Primary-source novelty triage

| Primary source examined | Established result | Boundary of the present claim |
|---|---|---|
| [Bačák2014](https://doi.org/10.1137/140953393), [author preprint](https://arxiv.org/abs/1210.2145) | Convergent general mean/median iterations in Hadamard spaces | General median algorithms are prior. We claim an explicit finite mixed-integer conic encoding and exact algebraic reduction. |
| [Benner, Bačák and Bourguignon2014](https://doi.org/10.1093/bioinformatics/btu461) | Implemented BHV posterior means and medians | Applied median estimation and iterative geodesic updates are prior. |
| [Botte2019 thesis](https://d-nb.info/1182033555/34), Chapters3–5 | No-unused-splits theorem; adjacent-orthant unfolding; origin-gate medians; orthant-based lower bounds and Weiszfeld-based heuristic | These facts and methods are credited. Direct examination of Chapter5, including Theorem5.3 and Section5.2.3, found an orthant heuristic, not the global split-mask MISOCP here. |
| [Goodwin, Lewis, López-Acedo and Nicolae2026](https://doi.org/10.1007/s10107-026-02334-4), [author full text](https://arxiv.org/html/2412.06730v4) | Stochastic and incremental Busemann-subgradient methods, approximation complexity, BHV median experiments | Approximation methods remain prior. This source does not supply the finite conic or exact algebraic formulation claimed here. |
| [Marcucci, Umenberger, Parrilo and Tedrake2024](https://doi.org/10.1137/22M1523790), [author PDF](https://groups.csail.mit.edu/robotics-center/public_papers/Marcucci21.pdf) | Mixed-integer convex shortest paths in graphs of convex sets | Mixed-integer convex path modeling is prior. Listing all BHV orthants as graph vertices can be exponential; our contribution is polynomial split-mask encoding after clipping and the short-path bound. No claim that general MICP path modeling is new. |
| [Owen–Provan2011](https://doi.org/10.1109/TCBB.2010.3), [author PDF](https://arxiv.org/pdf/0907.3942) | Support completeness and explicit affine geodesic legs | This is the essential cited background, not a new result. Theorems2.3–2.4 and Section4 yield at most d interior retirement events and d+1 legs, with common/pendant coordinates affine and zero legs padded. |
| [Basu–Pollack–Roy, second edition2006](https://doi.org/10.1007/3-540-33099-2) | Effective real quantifier elimination, real-root isolation, and semialgebraic sampling/global optimization | These standard algorithms supply the finite exact algebraic backend once the compact polynomial model is proved. No new general QE algorithm or Lean implementation of QE is claimed. |
| [Z3 primary guide](https://microsoft.github.io/z3guide/docs/theories/Arithmetic/) and [tactic documentation](https://microsoft.github.io/z3guide/docs/strategies/summary/) | Polynomial NRA engines and exact algebraic representations, with resource-limited unknown outcomes | The prototype uses only rational polynomial QF_NRA, no transcendental arithmetic. A definite threshold result can be used; timeout/unknown is explicitly no bound. No kernel proof is produced by these calls. |

Search families included `BHV median integer optimization`, `tree space median second-order cone`, `tree space median mixed-integer`, `phylogenetic median second-order cone`, and the primary source titles. Both search engines were used. No earlier global split-mask MISOCP for BHV medians was found. This is a bounded audit; independent publication-priority review remains necessary.

## Repository overlap and the important PR44 check

The original attempt was checked across all fetched branches and PRs1–105, with no earlier `kupczok2008.2` directory or Markdown mention. Baseline main was `0960bcc7ac47dc7e28b8be676aaefecac5665507`. The continuation used the refreshed inventory through PR251; only our PR200 median and PR246 PCA attempts overlap those catalogue questions.

The closest prior project work was read directly from commit `7ac57436ee143180f97385fc15ae7ea4fd09d895`, directory `owen2011-fast.1-orthant-socp-centroids`, [PR44](https://github.com/vltanh/phylogenetics-open-questions/pull/44). It proves a sparse conic **squared-distance** epigraph on a fixed orthant and a vertex-cover bound for comparing orthants. Its objective is a Fréchet mean. Taking square roots of its epigraph objective is not an immediate convex median model. The present construction instead represents actual finite paths and chooses all median/path topologies jointly with polynomially many binary split masks. The PR44 formulation and general mean algorithms are explicitly credited, not presented as new median discoveries.

The current full result strengthens the existing PR200 question directory, as authorized by the instruction to continue until the original problem is solved. The intermediate Partial-status revision is commit `40069786db6fc1e9a20ef17c549cc720a80dc8c0`. No new directory or independent duplicate question is created.

## Retained book acceleration and its predecessors

Botte's Theorem4.4 (pp.51–53) unfolds two adjacent orthants; Definition4.5, Lemma4.6 and Theorem4.7 (pp.54–55) cover completely incompatible orthants meeting at the origin and the majority-page rule. Lemma3.2 and Theorem3.4 (pp.42–47) establish deletion/no-unused-splits facts. The fixed-gate work is also prior: [Botte2021, TOP29,547–582](https://doi.org/10.1007/s11750-020-00551-4). [Hotz et al.2013](https://doi.org/10.1214/12-AAP899) supplies established open-book folding and mean geometry. [Comăneci2024, Section7.1](https://doi.org/10.1007/s00186-024-00869-w) led to the direct Botte audit by crediting BHV Fermat–Weber consensus properties to that thesis.

The retained two-program result adds a positive-dimensional common face, vector normal coordinates, exact atom balance, and a unique possible improving page. It remains a special-case acceleration. Its support condition no longer limits the scope of the general formulation.

## Claims and explicit limitations

- **Claimed:** the general polynomial-size mixed-integer conic reduction, exact global equivalence and attainment, finite rational-input algebraic algorithm using standard primitives, and exact certificates.
- Not claimed: polynomial optimization time, a radical formula, fixed algebraic output degree, or exact optimality from a floating-point solver status.
- Not claimed: novelty of iterative median estimation, open-book geometry, unused-split deletion, general mixed-integer path modeling, or real quantifier elimination.
- Not claimed: an efficient complete dual certificate for every instance. Balanced-axis certificates are sufficient; their subset replay can be exponential.
- The actual intrinsic finite-path construction is formalized. Classical BHV support completeness and standard split-orthant identification are explicitly cited geometric inputs; real algebraic backend algorithms are external background.
- The pinned build, independent Lean/NanoDa Comparator acceptance of all 45 targets, and a transitive audit of all 571 development declarations pass. Independent publication-priority review and human endorsement remain unclaimed.
