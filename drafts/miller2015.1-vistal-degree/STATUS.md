# Claimed — miller2015.1

**Original target.** Can hypersurfaces bounding fixed-source vistal cells in global NPC cubical complexes have irreducible components of arbitrarily high degree? Miller–Owen–Provan, Example 3.2, supplies a degree-four example and conjectures that the degrees are unbounded.

**Claimed resolution.** Yes. For every `k ≥ 0`, the explicit construction uses `k+3` maximal unit cubes in maximum dimension `k+3`. A fixed rational source determines a boundary separating vertex-crossing and edge-interior-crossing geodesics. The boundary's irreducible algebraic closure has degree exactly `2^(k+1)` in its height variable, and total degree at least `2^(k+1)`. This proves the unrestricted existential conjecture, rather than a restricted class that leaves its conclusion unsettled.

**Why it is an actual boundary.** Capped radial folding gives a nonexpanding map into each endpoint-sized collar. The explicit piecewise reverse fold has the correct face-crossing time, preserves segment lengths, and stays in the unit cubes. Minimizing the resulting one-edge cost gives the two itineraries and their common interior graph.

**Why the high degree is essential.** The concrete characteristic-zero rational-function tower has exact extension degree `2^(k+1)`. Every nonzero annihilating polynomial has at least that height degree. Analytic germs and Gauss's lemma identify the open real graph patch with the irreducible hypersurface; reducible artifacts from repeated squaring do not establish or enter the lower bound.

**Verification boundary.** The paper contains the full mathematical argument. Lean is a source-reviewed uncompiled draft. Its explicit certificates cover the new calculations, cube attachments, path reconstruction, crossing criterion, and field tower. CAT(0) convex gluing and the analytic-germ interpretation are stated external foundations. Elaboration, kernel verification, and independent human review remain pending; the status is therefore **Claimed**, not a verified or accepted solution.

**Further direction.** Exact total degree, fixed-dimensional complexity, and geodesic-coordinate Galois groups are separate questions. They are not needed to close the original target and are not claimed here.
