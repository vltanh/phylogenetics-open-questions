import NineFacets.Defs

noncomputable section

set_option autoImplicit false

namespace NineFacetsChallenge

open NineFacets

/-- The lower gap-run envelope on an attainable diagonal-count layer. -/
theorem attainableMinimum (p : Instance) (hp : Valid p) (paired : Bool) (d : ℕ)
    (hf : feasible p paired d) :
    (∀ path, witness p paired d path → minimum p paired d ≤ (counts p path).gaps) ∧
    (∃ path, witness p paired d path ∧ minimum p paired d = (counts p path).gaps) := by
  sorry

/-- The two upper lines give a sharp gap-run maximum for every feasible count. -/
theorem attainableMaximum (p : Instance) (hp : Valid p) (paired : Bool) (d : ℕ)
    (hf : feasible p paired d) :
    (∀ path, witness p paired d path → ((counts p path).gaps : ℤ) ≤ maximum p paired d) ∧
    (∃ path, witness p paired d path ∧ ((counts p path).gaps : ℤ) = maximum p paired d) := by
  sorry

/-- Endpoints and the two possible breakpoints generate the full hull. -/
theorem constantCandidateHull (p : Instance) (hp : Valid p) :
    alignmentPolytope p = convexHull ℝ (candidates p) := by
  sorry

/-- Tying the support values of both layers exposes exactly their tied local faces. -/
theorem tiedLayers (Q0 Q1 : Set LayerPoint) (w : LayerPoint) (h0 h1 : ℝ)
    (hu0 : ∀ u ∈ Q0, layerDot w u ≤ h0) (hu1 : ∀ u ∈ Q1, layerDot w u ≤ h1)
    (he0 : ∃ u ∈ Q0, layerDot w u = h0) (he1 : ∃ u ∈ Q1, layerDot w u = h1) :
    exposed (convexHull ℝ ((layer 0 '' Q0) ∪ (layer 1 '' Q1)))
      (coordinates (h0 - h1) (w 0) (w 1)) =
    convexHull ℝ ((layer 0 '' {u ∈ Q0 | layerDot w u = h0}) ∪
      (layer 1 '' {u ∈ Q1 | layerDot w u = h1})) := by
  sorry

/-- The one-exception hull has at most eleven vertices and nine intrinsic facets. -/
theorem uniformCounts (p : Instance) (hp : Valid p) :
    ∃ (vertices : Finset Point) (facets : Finset (Set Point)),
      vertices.card ≤ 11 ∧ facets.card ≤ 9 ∧
      (∀ u, u ∈ vertices ↔ extreme (alignmentPolytope p) u) ∧
      (∀ F, F ∈ facets ↔ relativeFacet (alignmentPolytope p) F) := by
  sorry

/-- The infinite sharp witnesses have exactly the displayed halfspace intersection. -/
theorem sharpFamilyInequalities (m : ℕ) (hm : 4 ≤ m) :
    alignmentPolytope (sharpInstance m) = {p | sharpInequalities m p} := by
  sorry

/-- Every member of the sharp family realizes both cardinality bounds in dimension three. -/
theorem sharpFamilyCounts (m : ℕ) (hm : 4 ≤ m) :
    let P := alignmentPolytope (sharpInstance m)
    affineDim P = 3 ∧
    ∃ (vertices : Finset Point) (facets : Finset (Set Point)),
      vertices.card = 11 ∧ facets.card = 9 ∧
      (∀ u, u ∈ vertices ↔ extreme P u) ∧
      (∀ F, F ∈ facets ↔ relativeFacet P F) := by
  sorry

end NineFacetsChallenge
