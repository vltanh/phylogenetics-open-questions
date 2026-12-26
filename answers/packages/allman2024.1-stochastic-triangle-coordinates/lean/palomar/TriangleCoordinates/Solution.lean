import TriangleCoordinates.Main

namespace TriangleCoordinatesChallenge

open TriangleCoordinates

theorem stochastic_image (o : Coordinates) :
    (∃ p : Parameters, Stochastic p ∧ observe p = o) ↔
      Basic o ∧ ∃ r : ℝ, Feasible o r := by
  exact TriangleCoordinates.stochastic_image o

theorem recover_stochastic (o : Coordinates) (r : ℝ) (ho : Basic o) (hr : Feasible o r) :
    Stochastic (recover o r) := by
  exact TriangleCoordinates.recover_stochastic o r ho hr

theorem observe_recover (o : Coordinates) (r : ℝ) (ho : Basic o) (hr : Feasible o r) :
    observe (recover o r) = o := by
  exact TriangleCoordinates.observe_recover o r ho hr

theorem recover_observe (p : Parameters) (hp : Stochastic p) :
    recover (observe p) (radius p) = p := by
  exact TriangleCoordinates.recover_observe p hp

theorem fibre_characterization (o : Coordinates) (ho : Basic o) (p : Parameters) :
    (Stochastic p ∧ observe p = o) ↔
      ∃ r : ℝ, Feasible o r ∧ recover o r = p := by
  exact TriangleCoordinates.fibre_characterization o ho p

theorem recover_injective (o : Coordinates) (ho : Basic o) (r s : ℝ)
    (hr : Feasible o r) (hs : Feasible o s)
    (heq : recover o r = recover o s) :
    r = s := by
  exact TriangleCoordinates.recover_injective o ho r s hr hs heq

theorem feasible_signs (o : Coordinates) (r : ℝ) (ho : Basic o) :
    Feasible o r ↔
      delta o/(1-o.c) < r ∧ r < 1-o.d ∧
      0 < P o r ∧ 0 < r*delta o-P o r ∧
      0 < H₁ o r ∧ 0 ≤ r*P o r*U o r-delta o*H₁ o r ∧
      0 < H₂ o r ∧ 0 ≤ P o r*V o r*delta o-r*H₂ o r := by
  exact TriangleCoordinates.feasible_signs o r ho

theorem objective_values (F : Coordinates → ℝ) (z : ℝ) :
    (∃ p : Parameters, Stochastic p ∧ F (observe p) = z) ↔
      ∃ o : Coordinates, Basic o ∧ (∃ r : ℝ, Feasible o r) ∧ F o = z := by
  exact TriangleCoordinates.objective_values F z

end TriangleCoordinatesChallenge
