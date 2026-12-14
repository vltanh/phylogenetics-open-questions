module
public import SPRScoring.Envelope
@[expose] public noncomputable section
namespace SPRScoring
open scoped Classical
open Finset SimpleGraph

theorem escape (w : ℝ) (h : 1 < w) :
    adjacent5 start5 neighbor5 ∧ (neighbor5 ∩ target5).card = 1 ∧
    ¬adjacent5 start5 target5 ∧
    (∀ t, valid5 t → adjacent5 start5 t → loss5 w neighbor5 ≤ loss5 w t) ∧
    (loss5 w neighbor5 < loss5 w start5 ↔ 7 < 5*w) := by
  have good : valid5 neighbor5 := by
    refine ⟨by decide +kernel,by decide +kernel,?_⟩
    simp [neighbor5,Set.Pairwise,Finset.disjoint_left]
  have no : ¬adjacent5 start5 target5 := by
    simp [adjacent5,start5,target5]
    decide +kernel
  refine ⟨?_,by decide +kernel,no,?_,(weightedTrap w h neighbor5 good).2.2.2⟩
  · exact ⟨by decide +kernel,{1,2},by decide +kernel,{3,4},by decide +kernel,
      Or.inr (by simp)⟩
  intro t g e
  exact (weightedTrap w h t g).2.2.1 (by rintro rfl;contradiction) e.1

end SPRScoring
