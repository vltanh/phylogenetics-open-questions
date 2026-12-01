# Source and novelty audit

## Selected question and priority

`libeskindhadas2009.2`, raised in 2009, asks for stronger NP-completeness when
both host and parasite phylogenies are reticulate. It was prioritized over the
same paper's open-ended heuristic questions because fixing all event times
would identify a sharp structural limit of the source polynomial algorithm.
The repository's main tree and existing PRs through #104 were screened by the
parent task before assignment; this exact question had no existing package or
identified PR. The task also excluded Li's common-cluster work and Wawerka's
pruning work, already addressed by other PRs.

## Primary sources inspected

1. R. Libeskind-Hadas and M. A. Charleston, *On the Computational Complexity of
   the Reticulate Cophylogeny Reconstruction Problem*, JCB 16(1), 105–117 (2009).
   DOI: https://doi.org/10.1089/cmb.2008.0084
   Institutional index: https://scholarship.claremont.edu/hmc_compsci/
   Full article text inspected via the author-article reproduction at
   https://www.academia.edu/120531940/On_the_Computational_Complexity_of_the_Reticulate_Cophylogeny_Reconstruction_Problem
   The institutional PDF at
   https://scholarship.claremont.edu/cgi/viewcontent.cgi?article=1904&context=hmc_fac_pub
   was blocked by HTTP 403. The article reproduction includes the journal
   pages and institutional provenance; no login or access-control bypass was
   used.
2. Y. Ovadia, D. Fielder, C. Conow, R. Libeskind-Hadas, *The Cophylogeny
   Reconstruction Problem Is NP-Complete*, JCB 18(1), 59–65 (2011).
   DOI: https://doi.org/10.1089/cmb.2009.0240
   Author manuscript inspected: https://www.cs.hmc.edu/~hadas/research/CophyNPC.pdf
   This later result concerns two trees and does not establish the claimed
   fixed-host/singleton-times restriction for reticulate parasites.
3. D. P. Dailey, *Uniqueness of colorability and colorability of planar
   4-regular graphs are NP-complete*, Discrete Mathematics 30(3), 289–293 (1980).
   DOI: https://doi.org/10.1016/0012-365X(80)90236-8
   Publisher abstract inspected. Its graph-colouring NP-completeness result
   is used as established background, not re-proved here.

## Exact source-model checks

- Both time functions are input interval-valued functions; singleton parasite
  windows are allowed, as are singleton host windows.
- Different nonadjacent events can have the same time. All graph arcs in the
  construction nevertheless have strictly increasing times.
- A parasite vertex has a single image, even with two incoming arcs. This is
  the equality mechanism of the variable merger chain.
- At an endpoint, codivergence requires distinct first host arcs for the
  children. Duplicating at that endpoint is not an alternative in the source's
  Section 3.1 recurrence.
- Not all children of a duplication may switch. Consequently a one-child
  merger cannot switch that only child.
- The source graph definition allows a single host tip, bounded indegree and
  outdegree, and reticulation stacks. Both constructed networks are binary.
- The tip map need not be injective. Every parasite tip maps to the one host
  tip in this construction.
- The general local predicate in `Semantics.lean` permits contemporaneous
  switch landings; no-switch is a derived property of this input family.

## Novelty search and boundaries

Searches included the original title and combinations of “reticulate
cophylogeny”, “fixed times”, “parasite network”, “NP”, and “coloring”. The source
article, the two-tree hardness result and later tree-oriented dynamic
programming/heuristic work were located. No earlier proof of this exact
fixed-host/singleton-times/reticulate-parasite restriction was found.
This is a bounded literature audit, not an exhaustive priority certification.

The first substantive route succeeded: a graph-colouring construction with a
fixed colour-test host. A padding-only route from the earlier hardness result
was considered and discarded because it would not settle the source's fixed
host-time boundary. General-degree merger combs were checked independently;
the manuscript and Lean proof use four-regular input presentations to give a
shorter structural proof with exactly three merger vertices per variable.

## Remaining work

The integration built the pinned project, checked dependencies and replayed
all 19 targets in Lean and NanoDa. The original question and local event
constraints were checked again against Sections 3 and 6 of the 2009 paper.

1. Obtain specialist review of the original reticulate-parasite event-map
   interpretation, especially if a user intends a different biological model
   with additional rules at parasite hybridization vertices.
2. Strengthen the host restriction if possible: the minimum host reticulation
   count needed for hardness and the tree-child/reticulation-visible boundary
   are not determined here.
3. This theorem does not supply a good approximation or a heuristic for
   feasible positive-cost instances. Those are separate questions.
