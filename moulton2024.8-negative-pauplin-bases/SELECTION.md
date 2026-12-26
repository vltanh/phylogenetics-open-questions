# Question selection and prior-work audit

**Selected:** `moulton2024.8`, **Partial**. Audited 29 November 2026 (America/Chicago).

The catalogue asks whether Moulton–Spillner–Wicke Theorem 7.2 can be generalized to all maximum-sized linearly independent split systems. Our result disproves automatic nonnegativity for that extension, including systems containing every singleton split, but leaves other generalizations open.

## Priority and repository clearance

Base main: `0960bcc7ac47dc7e28b8be676aaefecac5665507` in [vltanh/phylogenetics-open-questions](https://github.com/vltanh/phylogenetics-open-questions/tree/0960bcc7ac47dc7e28b8be676aaefecac5665507). The exact Phylogenetic diversity family has theoretical questions from 2024; the older 1992 and 2018 rows are experimental. Older adjacent-family questions were considered first: McCoy 2013.1 already has PRs #7/#62/#67; Nipperess 2013.1 has #138/#161 and 2013.2 has #160, so they were excluded. The weak-compatibility optimization question `bordewich2020.15` was checked but no new proof emerged in the bounded selection pass.

The coordinating agent searched the complete main tree beyond the catalogue for exact question IDs, `moulton2024`, `Pauplin`, `coronado2024`, `rPSD`, and related diversity terms. All 307 advertised branch names were inspected. GitHub PR searches covered all states, both exact IDs and author/topic terms. No prior approach to `.8` was found; its exact-ID query was repeated before selection. Branch names alone cannot exclude unpublished or unindexed work. The source layout follows `fischer2025-perfect.3-fixing-taxon-extremum` at the same base. No catalogue or unrelated result directory is changed by this contribution.

## Primary literature and claim boundary

1. **Moulton, Spillner and Wicke (2024), [Phylogenetic Diversity Indices from an Affine and Projective Viewpoint](https://doi.org/10.1007/s11538-024-01332-x)**. Publisher HTML was read, especially Section 7 (cut matrix, right inverses, generalized Pauplin coefficients, completeness, Theorem 7.2) and Section 8 (the exact question). The full circular theorem gives nonnegative coefficients. Section 7 already exhibits negative coefficients for some right inverses of non-full circular systems. We explicitly credit that known negative phenomenon. The new obstruction concerns a *unique* inverse of a full independent basis containing every singleton split, an explicit all-order quadratic negative family, and a density obstruction. It does not claim that all previous right-inverse constructions were nonnegative.
2. **Bryant and Dress (2007), [Linearly independent split systems](https://doi.org/10.1016/j.ejc.2006.04.007)**. The primary source establishes the broader combinatorial setting and maximum dimension. The present proof supplies its own explicit two-sided cut-map inverse and uses no unproved rank assertion from that paper.
3. Searches with both web engines used the exact source title, author names, `Pauplin linearly independent`, `generalized Pauplin negative`, `maximum split systems`, and combinations of `singleton`, `two-taxon`, and `nonnegative`. No source was found stating this explicit family or the broad density obstruction. This is a bounded literature search, not a certified priority claim. Source authors have not been contacted.

The full basis has no alternate right inverse, so its bad coefficient cannot be repaired by changing that inverse. However, other complete diversity indices on the same split system can remain nonnegative. The density consequence always retains the assumption **every singleton split is present**; it does not cover arbitrary pair-only bases.

## Established result and what remains open

For every n ≥ 5, omit the n edges of a triangle with all remaining vertices attached to one triangle vertex; include all singleton splits and the two-taxon splits for the other pairs. The cut matrix has an explicit inverse for arbitrary right-hand sides, and its generalized Pauplin matrix has coefficient −(n−1)(n−4)/8. Negative scores are unbounded even for strictly positive split weights summing to one. Any all-singleton system with more than n two-taxon splits has a negative coefficient whenever a right inverse exists. Consequently every maximum independent basis containing every singleton and otherwise only two-taxon splits fails positivity for n ≥ 6.

The broader question of other generalizations of Theorem 7.2 is open. No minimal-order classification is claimed as a formal theorem: the included exact enumerations at n = 4 and n = 5 are supplementary computational evidence. Lean proofs have been reviewed as source, with an independent agent checking the literal matrix and source coefficient bridge; they have not been elaborated or kernel-checked.

## Continuation: complete subclass and remaining gap

The continuation closes nonnegativity for the entire maximum independent class containing every singleton and otherwise only two-taxon splits. The exact criterion is **n = 5 and every selected-pair degree equals two**. The proof uses only literal cut equations, the local degree bound and matrix injectivity. A local obstruction now also excludes any all-singleton system with a taxon in three selected pair splits, even if larger splits are present. No signless-incidence rank theorem is assumed by these proofs.

The broader statement “a full independent all-singleton basis has nonnegative generalized Pauplin coefficients only if it is circular” remains **unproved**. The promising minimum-cut argument requires proving that every unselected cut has weight at least one; selected unit-cut equations and pair nonnegativity have not been shown to imply that condition. No count of sampled instances substitutes for that missing implication.

Bounded exploratory searches checked 100,000 randomly selected all-singleton full-row systems at each of n = 6, 7 and 8 using floating-point nullspace solves. No positive noncircular candidate was detected. Further diagnostic enumerations used degree-D nonnegative integer edge weights, normalized by D: (n,D) = (6,4), (6,8), (7,4), (8,3), (8,4), respectively covering 3,355; 245,870; 93,708; 190,050; and 3,535,448 weighted graphs. Unit-cut matrices were screened for rank modulo 101; no noncircular full-rank candidate was detected. **These are exploratory screens, not exhaustive rational-rank certificates:** rank can decrease modulo a prime, and floating-point solves can misclassify singular systems. They support no theorem or negative existence claim and are outside the formal verification boundary. The proof package instead records the exact class characterization established above.

A possible further extension uses the graph H of omitted pairs: the cut map reduces to its unsigned vertex-edge incidence matrix after selected coordinates are recovered. The classical nonsingularity criterion for square incidence matrices involves odd unicyclic components (Bapat, *Graphs and Matrices*, Chapter 2, Lemma 2.18; [primary text](https://archive.math.arizona.edu/kglasner/math443/Graphs_and_Matrices_text.pdf)). That graph-rank result was found in literature, and is not claimed as new, assumed as a Lean hypothesis, or included as an additional unformalized theorem here.

## Deferred Coronado investigation

The following records the earlier route and why no separate result PR was made.

### Coronado 2024 audit — parked, no new result claimed

Audited 2026-11-29. Catalogue questions coronado2024.1 and .2.

### Primary-source findings

- Coronado, Riera, Rossello, *An interchange property for the rooted phylogenetic subnet diversity on phylogenetic networks*, J. Math. Biol. 89:48 (2024), DOI https://doi.org/10.1007/s00285-024-02142-4 . Full publisher HTML read, especially Sections 2.1, 3, 4 and 5: https://link.springer.com/article/10.1007/s00285-024-02142-4 . rPSD equals AllPaths-PD. The semi-d-ary restriction bounds reticulation indegree, not tree outdegree. A network is level-k if every blob has at most k reticulations.
- Theorem 1 allows either (|A|,|B|)=(1,0), or 1<=|B|<|A|<=d for k=1; for k>=2 it allows 1<=|B|<|A|<dk and |A|-|B|<=(d-1)k. Reachability asks whether **every** optimal m-set is reachable from **some** optimal predecessor of one of the previous (d-1)k sizes. It is stronger than existence of a polynomial optimizer and different from proving that one arbitrary previous optimum suffices.
- Holtgrefe et al., *PaNDA: Efficient Optimization of Phylogenetic Diversity in Networks*, J. Computational Biology, published online September 8, 2026, DOI https://doi.org/10.1177/15578666261481955 . Primary publisher abstract https://journals.sagepub.com/doi/10.1177/15578666261481955 and author publication list https://www.nielsholtgrefe.nl/publications/ checked. It gives an exact algorithm for the same all-path score on bounded-scanwidth networks, hence bounded-level networks. The software is https://github.com/nholtgrefe/panda . The bioRxiv precursor https://doi.org/10.1101/2025.11.14.688467 was located but full-text access returned 403 in this session. The generic polynomial-optimization direction is therefore already addressed in literature. This does not establish the precise greedy optimal-family recursion of Coronado et al.
- van Iersel et al., *Phylogenetic Network Diversity Parameterized by Reticulation Number and Beyond* (RECOMB-CG 2025), DOI https://doi.org/10.1007/978-3-031-94928-9_7, concerns a different inheritance-probability Network-PD score. Its level-1 hardness must not be applied to rPSD.
- Exact-title/author searches with both search engines, and searches for rPSD / AllPaths-PD / greedy / level-3 / 2025 / 2026, found no published resolution of the particular greedy recursion. This bounded search does not certify novelty or absence of a solution.

### Bounded experiments, no proof of the open property

All objectives used integer arithmetic; all optima, not merely a tie-broken representative, were checked within each tested instance. Random seeds were fixed in temporary scripts.

1. 20,000 weighted disjoint collections of symmetric semi-4-ary level-1 blobs, arm counts [2,3,4,4]. No failed allowed predecessor was found.
2. 20,000 weighted disjoint collections of symmetric semi-5-ary level-1 blobs, arm counts [3,4,5,5]. No failed allowed predecessor was found.
3. 1,000 generated binary network topologies with 12 leaves and 3 total reticulations, 20 weightings per topology (20,000 instances). No failed allowed predecessor was found. At most 3 total reticulations implies level at most 3.
4. 100,000 collections of three rooted binary network blocks, each with 7 leaves and 3 total reticulations (21 leaves in the combined network, 9 total reticulations, level at most 3). For each block all leaf subsets were evaluated exactly; the global optimum families were combined across cardinality allocations. No failed allowed predecessor was found.

These non-exhaustive searches do not settle either question. No theorem beyond published results was obtained. The attempt was parked to pursue a source-faithful obstruction for moulton2024.8. No research-result PR is justified for this audit alone.
