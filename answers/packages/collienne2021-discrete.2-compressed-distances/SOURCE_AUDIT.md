# Source, selection, and research record

## Exact catalogue question

- ID: `collienne2021-discrete.2`.
- Family: Ranked trees and trees with different taxon sets; hub: geometry.
- Lena Collienne, Kieran Elmes, Mareike Fischer, David Bryant, Alex Gavryushkin,
  *Discrete coalescent trees*, Journal of Mathematical Biology 83, 60 (2021).
- DOI: https://doi.org/10.1007/s00285-021-01685-0
- Open full text: https://pmc.ncbi.nlm.nih.gov/articles/PMC8571255/
- PDF inspected: https://d-nb.info/125049561X/34
- Original question: Section 5, page 23; also Section 4.3, page 22. Improve distance
  computation beyond the `O(m n)` full-path algorithm.
- Definitions: Section 2. Algorithm 3 and its proof: Section 3, pages 11–12.
- Theorem 1 transports the ranked-tree shortest-path result to DCT_m.

## Attribution boundary

The older ranked-tree algorithm and its optimality are due to Collienne and
Gavryushkin, *Computing nearest neighbour interchange distances between ranked
phylogenetic trees* (2021), https://doi.org/10.1007/s00285-021-01567-5 .

This draft keeps the exact target-cluster strategy and uses the source's
shortestness and prefix-preservation results. The new part is the finite
stable-gap formula and event-driven implementation that avoids iterating over
all times and over every unit length move. It does not claim to have invented
FindPath, FindPath+, ranked NNI, or the general principle of run compression.

## Previous repository work

At selection, all fetched branch roots were screened against the question ID.
No package for `collienne2021-discrete.2` or the adjacent discrete-time questions
was found. Existing geometry work on certified BHV bounds, centroid SOCPs,
open-book hulls, tropical medians, signed means, Tuffley bounds, Wald curvature,
and principal-component counterexamples was excluded from selection.

## Later-source check

Searches performed 29 November 2026 included:

- `"discrete coalescent trees" faster distance quadratic`
- `"FindPath+" algorithm "O" distance`
- `"discrete coalescent" "compressed"`
- `"discrete coalescent" "distance" 2025 2026`

Primary results retrieved the original article, the original ranked-tree paper,
the author's publication list and thesis. No later publication resolving the
height dependence was found in this bounded search. This is not an exhaustive
priority certification; further literature and human review remain appropriate.

## Important source details

1. A rank move exchanges actual consecutive integer times. Merely adjacent
   occupied ranks at times separated by a gap are not directly swappable.
   The acceleration first lowers through that gap.
2. The source's gap phase pushes a whole consecutive occupied block upward,
   not only the first node. The exact formula is `max(u_j, r+j)`.
3. Reverse-order long blocks have the same endpoint and cost as the source's
   gap phase; they need not use its exact elementary move order.
4. The root is an internal vertex and must be processed. The implementation
   handles distinct root times and the two-taxon case.
5. The separate caterpillar runtime in the source is `O(n sqrt(log n))`.
   The original selection snapshot transcribed this incorrectly; the current catalogue has the source bound `O(n sqrt(log n))`. This package does not claim that separate question.

## Result and remaining work

Established: all-input exact `O(n²)` arithmetic/word algorithm, explicit
`O(log m + log n)` word size, linear working memory, quadratic block witness,
source-simulation proof, raw-tree implementation and independent verification.

Remaining: independent human/novelty review; subquadratic ranked-tree distance; the separate caterpillar
bound; real-valued t-space approximation and geodesics. The package has not been
submitted to an external registry.

## Integration source review — 30 November 2026

The complete original article was read from the local published PDF. Section 2 gives the distinct positive integer clocks, unit moves and height ceiling. Algorithm 3 on pp.11–12 scans every time, pushes the complete consecutive block at absent target times, and lowers the target MRCA at occupied target times. Section 5 p.23 explicitly asks for faster scalar distance computation. The proof and executable retain these exact moves, the root phase, arbitrary input taxa and binary-encoded heights.

Collienne’s [2021 thesis, *Spaces of phylogenetic time trees*](https://hdl.handle.net/10523/12606), Section 4.2.2 p.78, already describes combining consecutive length moves into a single distance increment. Its Algorithm 4 on p.77 still scans all times; Section 5.3.1 p.109 retains the O(mn) path bound and the distance-invariant question. The inspected passages provide the long-move idea but do not supply the whole-gap formula or a uniform quadratic scalar-distance analysis. Those parts are the proposed extension here. The manuscript now credits that prior observation explicitly. The original support/shortestness theorem is credited separately.

Targeted current searches for DCT distance acceleration and FindPath+ found the original article, ranked-tree predecessor and author’s thesis/publication list. No complete published resolution of the precise uniform bound was verified. This bounded source check supports retaining Claimed, with provisional priority, rather than marking the question Solved or attaching Literature for a full resolution. One canonical package addresses this ID; the adjacent caterpillar and real-time questions have different scopes.
