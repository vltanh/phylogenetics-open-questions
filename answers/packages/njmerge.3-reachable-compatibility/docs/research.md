# Selection and literature audit

Audit date: November 29, 2026 (America/Chicago).

## Repository screen

The work began from main commit `0960bcc7`, scanning all locally fetched remote branches
and complete git path history. The coordinator independently screened all PRs through
a 325-PR inventory. Exact `njmerge.2`/`.3` identifiers, NJMerge, exact-compatibility,
reachable-state and occurrence-identification descriptions produced no preceding
research package. All 286 PR bodies in the earlier full inventory were also searched.

Existing supertree results were excluded, including the `smirnov2020.2-guide-degradation`
branch, `sdm.3-separator-gauges`, Wilkinson consensus-property branches, and earlier
Jansson triplet-optimization packages. This result concerns compatibility during NJMerge
and does not extend those prior results under a new question identifier.

## Older candidates checked first

| Question | Audit finding | Decision |
| --- | --- | --- |
| `gent2003.1` | Moore–Prosser (2008), sections 4 and 6.4, explicitly encode unresolved fans, distinguish hard/soft polytomies, and give a conflict-handling GreedyBuild scheme. | Already substantially answered in literature; do not package these as new results. |
| `gent2003.2` | The same paper replaces toolkit primitives by specialized bounds-consistency propagation and supplies polynomial constraint-based supertree construction. | The requested efficiency improvement is already established. |
| `sdm.1` | Criscuolo–Gascuel's 2008 work on fast NJ-like methods directly handles incomplete distance matrices. General accuracy under arbitrary masks remains broad. | Literature already addresses the practical direction; defer. |
| `sdm.2`, `superfine.2`, `moon2017.1/.2` | Broad weighting/backbone/property programmes; no sufficiently strong untouched finite theorem was isolated in the time-bounded first screen. | Defer without claiming closure. |
| `njmerge.2` | NJMerge-2 in the 2019 TreeMerge paper already supplies a failure-free pairwise strategy preserving the stated near-additivity guarantee. | Credit this known positive result; do not rediscover it. |
| `njmerge.3` | Generic compatibility hardness is cited, but a reduction preserving genuine reachable states and the NJ ordering was not located. | Selected for a precise reachability/complexity result. |

## Primary sources

1. Molloy and Warnow (2019), [NJMerge](https://doi.org/10.1186/s13015-019-0151-x),
   [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC6642500/).
   The NJMerge section specifies pairwise compatibility and the actual relabeling operation;
   the conclusions ask for an exact test. It also mentions the stronger test obtained by
   rooting every constraint containing the new label. **Our theorem concerns the published
   pairwise version. It is not proved here for that stronger local-family test.**
2. Steel (1992), [The complexity of reconstructing trees from qualitative characters
   and subtrees](https://doi.org/10.1007/BF02618470),
   [author PDF](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/complexity.pdf).
   Supplies arbitrary Quartet Compatibility NP-completeness. We do not cite it as a
   special theorem about thin profiles or NJMerge trajectories.
3. Haws, Hodge and Yoshida (2011),
   [Optimality of the neighbor joining algorithm and faces of the balanced minimum
   evolution polytope](https://doi.org/10.1007/s11538-011-9640-x),
   [author preprint](https://arxiv.org/abs/1004.2073).
   Its general order-realization result predates this note and is explicitly credited.
4. Molloy and Warnow (2019), [TreeMerge](https://doi.org/10.1093/bioinformatics/btz344),
   [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC6612878/).
   Section 2.3/Theorem 4 gives the always-successful NJMerge-2 strategy.
5. Moore and Prosser (2008), [The Ultrametric Constraint and its Application to
   Phylogenetics](https://doi.org/10.1613/jair.2580),
   [author PDF](https://www.dcs.gla.ac.uk/~pat/cpM/papers/live-2580-4021-jair.pdf).
   Section 4.2 encodes fans by equality constraints; Section 4.3 establishes the improved
   propagator-based construction; Section 6.4 gives GreedyBuild for conflicting data.
6. Criscuolo and Gascuel (2008), [Fast NJ-like algorithms to deal with incomplete
   distance matrices](https://pmc.ncbi.nlm.nih.gov/articles/PMC2335114/).

Searches included `NJMerge reachable`, `NJMerge exact compatibility hardness`,
`NJMerge NP-hard compatibility`, and `neighbor joining every agglomeration order
realizable`. Both available search engines were used. The exact reachable-state
reduction was not found; this is bounded search evidence, not a proof of bibliographic priority.

## Established and remaining

Established in the draft: universality for pairwise-compatible quartet profiles;
accepted copy-identification trajectories; explicit integer strict-metric forcing;
polynomial representation size; NP-completeness by composition with classical hardness.

Open here: exact compatibility after a single merge with a globally compatible prefix;
the stronger all-new-label-containing-family acceptance rule; effective parameterized
or restricted-overlap algorithms; practical accuracy and runtime improvements;
independent novelty assessment and kernel checking.
