module

public import FilteredBinary.Main

@[expose] public section

namespace FilteredBinaryChallenge

open FilteredBinary

theorem pairMass_formula (e : Edges) (i : Fin 10) :
    pairMass e i = weight (coordinates e) i / 32 := by
  exact FilteredBinary.pairMass_formula e i

theorem exact_fiber (q q' : Coordinates) (hq : Admissible q) (hq' : Admissible q') :
    coordinateObservation q' = coordinateObservation q ↔
      ∃ z : ℝ, 1 < z ∧ 1 < fiberY q z ∧ q' = fiber q z := by
  exact FilteredBinary.exact_fiber q q' hq hq'

theorem fiber_admissible_iff (q : Coordinates) (hq : Admissible q) (z : ℝ)
    (hz : 1 < z) (hw : 1 < fiberY q z) :
    Admissible (fiber q z) ↔
      s q < z ∧ r q < fiberY q z ∧
      r q*s q+t q < r q*z+s q*fiberY q z ∧
      s q*t q+fiberY q z-r q < (t q+h q)*z ∧
      r q*t q+z-s q < (t q-h q)*fiberY q z := by
  exact FilteredBinary.fiber_admissible_iff q hq z hz hw

theorem positive_dimensional_fiber (e : Edges) (he : ValidEdges e) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℝ, |z - X (coordinates e)| < ε →
      ValidEdges (realize (fiber (coordinates e) z)) ∧
      observation (realize (fiber (coordinates e) z)) = observation e ∧
      (z ≠ X (coordinates e) → realize (fiber (coordinates e) z) ≠ e) := by
  exact FilteredBinary.positive_dimensional_fiber e he

theorem generic_exact_fiber (q : Edges) (hq : ValidEdges q)
    (p : GenericEdges) (hp : ValidGenericEdges p) :
    genericObservation p = observation q ↔
      ∃ z : ℝ, 1 < z ∧ 1 < fiberY (coordinates q) z ∧
        Admissible (fiber (coordinates q) z) ∧
        p = embed (realize (fiber (coordinates q) z)) := by
  exact FilteredBinary.generic_exact_fiber q hq p hp


end FilteredBinaryChallenge
