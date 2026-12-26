# Selection and prior-work audit

Audit date: November 29, 2026 (user-facing date). Repository baseline:
`0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Question selected

`collienne2021.2`, *Computing Nearest Neighbour Interchange Distances Between Ranked
Phylogenetic Trees* (Collienne and Gavryushkin, 2021), Section 5, question (1):
classify weights for the cluster property and compare them with efficient
shortest-path weights.

Chosen because the uniform high-weight obstruction addresses an entire parameter
half-line for arbitrary taxon counts and invalidates a natural algorithmic pruning
principle. The source question is from 2021; older neighboring questions were
assigned to parallel research lanes. This package addresses only this question.

## Repository audit and exclusions

The coordinating agent searched the catalogue, main-tree paths/content, PRs, and
308 branch histories. The current main tree has no directory for the selected
question, and no matching previous branch/PR approach was found. The clean
checkout is separate from other active workspaces.

The following attractive ranked-tree candidates were excluded as previously
approached, even though the catalogue main row still said open:

| Question | Existing repository work | Decision |
| --- | --- | --- |
| `collienne2021-discrete.2` | [PR #208](https://github.com/vltanh/phylogenetics-open-questions/pull/208), quadratic compressed distance algorithm | Stop after initial compression idea; no duplicate package |
| `collienne2021-discrete.1` | [PR #283](https://github.com/vltanh/phylogenetics-open-questions/pull/283), caterpillar formula | Exclude |
| `collienne2021-discrete.5` | [PR #244](https://github.com/vltanh/phylogenetics-open-questions/pull/244), grid limit and sharp error | Exclude |

The discrete-tree paper's caterpillar complexity is `O(n sqrt(log n))`; the catalogue
wording `O(sqrt(n) log n)` is a transcription error. No shared catalogue file is
changed by this one-directory PR.

## Primary sources inspected

1. **Collienne and Gavryushkin (2021)**,
   [publisher full text](https://link.springer.com/article/10.1007/s00285-021-01567-5),
   [PMC mirror](https://pmc.ncbi.nlm.nih.gov/articles/PMC7835203/).
   Section 1 gives the ranked-cluster representation and weighted move definitions.
   Section 4, Proposition 2, already proves failure of FindPath optimality at
   `rho != 1`; its high-weight four-taxon endpoints share no proper clade. Section 5
   explicitly asks the weighted cluster question. We credit those results rather
   than present algorithm-specific failure as new.
2. **Collienne, Elmes, Fischer, Bryant and Gavryushkin (2021)**,
   [publisher full text](https://link.springer.com/article/10.1007/s00285-021-01685-0),
   [PMC mirror](https://pmc.ncbi.nlm.nih.gov/articles/PMC8571255/),
   [authors' source repository](https://github.com/bioDS/rnni_geometry_paper).
   Section 4.1 defines the strong cluster property; Theorem 2 proves it at unit
   rank weight. Their DCT distance questions were considered only for initial
   prioritization and excluded after the repository audit.
3. **Collienne (2020), Otago seminar slides**,
   [PDF](https://lenacoll.de/talks/2020_CS_Otago.pdf), dated April 24, 2020.
   Displayed slide 28 (PDF pages 38–40) states a small-weight hardness condition
   `0 < rho < 1/Delta(RNNI)`. The bound depends on input size; later shorthand
   “small rho” is not treated here as a fixed-positive-weight classification.
   The high-weight slides 39–40 (PDF pages 64–66) give the same four-taxon
   FindPath counterexample and leave other weights open. No uniform weighted
   cluster obstruction was found in these slides.
4. **Ranked Subtree Prune and Regraft (2023)**,
   [publisher article](https://link.springer.com/article/10.1007/s11538-023-01244-2).
   Search results and abstract were checked for overlap; this is a different
   rearrangement graph. No claim about its complexity is made here.
5. **Moulton and Spillner (2025), Spaces of ranked tree-child networks**,
   [publisher article](https://doi.org/10.1007/s00285-025-02265-2).
   Checked as recent related literature. Its unweighted network/maximal-chain
   extension is not a weighted RNNI cluster classification.

## Search record

Both general and higher-coverage web searches were used; the novelty assessment
rests on primary articles and the author's slides, not aggregator summaries.
Representative queries:

- `Collienne Gavryushkin ranked nearest neighbour interchange rho shortest path cluster property weighted 2021 2025`
- `"RNNI" "rho" complexity weighted cluster 2025 2026`
- `"RNNI" "cluster property" rho`
- `"RNNI" "rank moves" "weight" cluster`
- `"ranked" "cluster property" "weighted" trees`
- `"ranked nearest" "cluster" "rho" -"Computing nearest" -researchgate -scilit -paperity`
- `"ranked nearest neighbour interchange" weighted cluster 2026`
- `"RNNI(ρ)" "cluster property" 2024 2025 2026`
- `"Discrete coalescent trees" algorithm faster distance`
- `"DCT" "FindPath" faster algorithm distances 2024 2025 2026`

No source found in this search proves the arbitrary-taxon obstruction for every
fixed `rho>1`. This documents the search performed; it is not a certificate that
no unpublished or unindexed proof exists.

## Scope and stopped directions

The initial DCT compression route was stopped immediately when PR #208 was found.
A search for a uniform low-weight analogue did not yield a proof, so that part is
explicitly left open rather than included as a claim. The result retained here
quantifies over all preserving paths, uses arbitrary `k`, and provides a strict
cost comparison for every `rho>1`. Numerical graph searches were used only to
check the construction and formulate the general proof.
