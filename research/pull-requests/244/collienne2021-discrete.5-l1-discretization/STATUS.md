# Result status: Partial

## Original scope

Catalogue question `collienne2021-discrete.5` asks:

> Find a way to discretise time-trees so that DCTm distances can be used to approximate distances between time-trees in t-space, given that the choice of discretisation drives the complexity of computing shortest paths.

Source: Collienne et al., *Discrete coalescent trees* (2021), Section 5, [DOI](https://doi.org/10.1007/s00285-021-01685-0). The original t-space metric is piecewise **Euclidean**, as specified by Gavryushkin and Drummond, [published version](https://arxiv.org/html/1410.3544v5), Section 5.1.

## Established result

For all ranked topologies and weak nonnegative time profiles, the natural unit-cost DCT discretization has an exact rank-slack identity and converges to the intrinsic **L1** metric. A direct zero-spacing evaluator computes that metric in O(n²) exact arithmetic operations. Subtracting the ranked correction gives sharp error at most (n−1)δ. The result handles tied times and arbitrary ranked refinements.

The exact L1 answer provides sharp Euclidean bounds `d1/sqrt(n−1) ≤ d2 ≤ d1`, and a concrete chamber itinerary yields an improved upper certificate. Both norm factors are sharp. A common scalar rescaling of this natural family cannot recover Euclidean distance uniformly in dimensions at least two.

## Remaining gap

The package does **not** give a discretization whose ordinary scaled DCT distances converge to the original Euclidean metric with arbitrary accuracy. It also does not compute a globally optimal Euclidean itinerary. The L1 characterization and Euclidean certificates therefore constitute partial progress on the original question, even though they answer the natural-grid limit question completely.

## Next closure route or reason to pivot

A full answer needs either a genuinely Euclidean-convergent construction or an impossibility theorem covering the full intended class of discretizations. One possible route is a directional refinement with Euclidean-weighted multi-coordinate moves, together with a global approximation guarantee; such a modified graph is not automatically the original DCT metric and must not be relabelled as one. Another route could use DCT distances as admissible bounds in a certified search over Euclidean chamber itineraries, with an explicit error and complexity analysis.

The present unit-cost limit has a proven norm obstruction, so repeatedly refining its grid cannot close the gap. The ranked/discrete track pivots to another untouched question instead of claiming the original Euclidean problem solved.

The Lean files remain **source-reviewed, uncompiled drafts**. Mathematical scope and machine-verification status are separate: this result is Partial even if its supplied proofs later compile.
