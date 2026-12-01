# Source and novelty audit

Audit date: 29 November 2026 (user-facing date). This is a bounded primary-source and repository-history search, not a claim that the entire literature has been exhausted.

## Selected catalogue question

**`collienne2021-discrete.5`** asks for discretizing real-valued time trees so that discrete coalescent distances approximate the original time-tree distance. The authoritative wording and context are in Section 5, final discussion, of the 2021 paper below. Repository PR metadata refreshed by the coordinating agent through PR #213 showed no previous attempt for this question. The companion `.2` question was completed in the previous batch and is cited as prior work, not relabelled as this contribution.

The related caterpillar-distance question `.1` was briefly triaged: a shared-cherry-leaf subclass admits a weighted-inversion approach, but the disjoint-cherry case was not resolved. That restricted route was not packaged. The present `.5` result applies to arbitrary ranked topologies and all weak nonnegative time profiles.

## Primary sources actually used

1. **Lena Collienne, Kieran Elmes, Mareike Fischer, David Bryant, Alex Gavryushkin (2021), “Discrete coalescent trees.”** Journal of Mathematical Biology 83, 60. [DOI](https://doi.org/10.1007/s00285-021-01685-0), [full primary text](https://pmc.ncbi.nlm.nih.gov/articles/PMC8571255/).

   The definitions specify positive integer internal times, unit length moves, and consecutive-time rank/NNI moves. Algorithm 3 and Theorem 1 provide FindPath+, its bottom-up target-prefix invariant, and shortestness. Section 5 asks the discretization question. The source schedule of topology events is the ranked FindPath schedule; time gaps change length moves, not this schedule. Its root-height bound permits a finite `m` at least the maximum endpoint root height.

2. **Alex Gavryushkin and Alexei J. Drummond (2016), “The space of ultrametric phylogenetic trees.”** Journal of Theoretical Biology 403, 197–208. [DOI](https://doi.org/10.1016/j.jtbi.2016.05.001), [published arXiv v5 text](https://arxiv.org/html/1410.3544v5), [PDF](https://arxiv.org/pdf/1410.3544v5).

   Section 5.1 uses weakly ordered time-coordinate chambers with equal-time face gluing and the standard piecewise Euclidean metric. This is the essential L2 source model. The published text is arXiv v5, not an older draft. An obsolete early version circulated with a hardness assertion that was removed from the published version; this package does not inherit that assertion.

3. **Lena Collienne and Alex Gavryushkin (2021), “Computing nearest neighbour interchange distances between ranked phylogenetic trees.”** Journal of Mathematical Biology 82, 8. [DOI](https://doi.org/10.1007/s00285-021-01567-5).

   Supplies ranked FindPath shortestness and the standard consecutive-rank RNNI description. The coalescent-chain characterization is attributed to the supplement of the 2021 DCT paper by the explicit later primary presentation below.

4. **Vincent Moulton and Andreas Spillner (2025), “Spaces of ranked tree-child networks.”** Journal of Mathematical Biology 91, 32. [Primary article](https://link.springer.com/article/10.1007/s00285-025-02265-2), [DOI](https://doi.org/10.1007/s00285-025-02265-2).

   Immediately after Theorem 3.2, all-(1) maximal chains correspond bijectively to ranked binary trees. Section 4 immediately after Fact 4.1 states the one-intermediate-partition characterization of rNNI adjacency, attributing it to the supplement of Collienne et al. (2021). This is the precise explicit source for the formal `RankedChamber` and `ChamberAdj` model. These identifications are background, not claimed as new formalized classification theorems.

5. **Companion research draft, “Computing discrete coalescent distances without iterating over time.”** Repository directory `collienne2021-discrete.2-compressed-distances`, The-Anh Vu-Le with OpenAI ChatGPT, 2026.

   Supplies the stable suffix-gap compression and raw array implementation used as an algorithmic starting point. This is an AI-assisted research draft in the same project, not an independently published result. The present package is standalone and does not import its Lean library. The new proof directly treats the three clock operations and proves the exact staircase identity. The old executable is retained, with attribution, only as a discrete comparator.

## Novelty queries and finding

Primary-source searches included these phrases and combinations:

- `"discrete coalescent" "L1" distance`
- `"t-space" "Manhattan" phylogenetic`
- `phylogenetic "t-space" "L1" geodesic`
- `"coalescent" "Manhattan distance" tree space`
- `"discrete coalescent trees" limit metric approximation`

No retrieved primary source stated the exact rank-slack identity, the global L1 metric identification with a quadratic zero-spacing evaluator, or the sharp corrected `Nδ` bound. The elementary finite-dimensional L1/L2 norm comparison is standard; its use as a sharp global time-tree certificate follows from the new metric identification. Novelty is claimed for this combination of exact characterization and general algorithm, not for norm equivalence itself.

## What is new and what remains

New: the exact finite-grid slack decomposition, general L1 limit and direct evaluator, quantization independent of tied refinements in the limit, sharp centered finite-grid error, and concrete Euclidean certificates. The proofs work for all finite taxon counts, not a tested small subset.

Open: a globally optimal Euclidean itinerary, an exact polynomial-time algorithm for the original Euclidean metric, or a better uniform Euclidean approximation from a richer discrete move set. The supplied itinerary can be shortened within each chamber, but is not asserted globally Euclidean-optimal. We have not ruled out a different discretization with different move costs or diagonal moves that approximates L2.

## Source-to-formal boundary

The formal `RankedChamber` is a maximal chain of valid lineage partitions; `ChamberAdj` changes one intermediate partition. `UnitGridWalk` uses actual positive, strictly ordered integer clocks, unit coordinate changes, and adjacency switches at unit gaps. `IntegerPaths` and `UnitGrid` prove exact equivalence with the compact Manhattan-segment representation. The imported mathematical premise is integer FindPath+ shortestness for its fixed topology schedule, written as an ordinary theorem parameter `UnitGridMinimum` or its proved-equivalent `GridMinimum`.

The new continuous comparison is not assumed. `Walks` constructs quantized and projected finite paths, while `Program` and `Metric` prove the quantitative limit and identify the intrinsic infimum. `Height` supplies endpoint-preserving clipping competitors for either norm. The standard equivalence of the published glued space with finite chamber walks, the coalescent-chain model identifications, and the source FindPath+ theorem are cited background. See `THEOREM_MAP.md` for the exact new proof correspondence.
