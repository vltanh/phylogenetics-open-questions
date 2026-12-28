module

public import ReticulationMoments.Defs

set_option autoImplicit false

@[expose] public section

namespace ReticulationMoments.Proof

open MeasureTheory Finset

noncomputable section

variable {R I : Type} {X : I → Type}

variable [Fintype R] [DecidableEq R]

theorem eliminate_one {κ : R → Type} [∀ r, Fintype (κ r)] (r : R)
    (weight : (t : R) → κ t → ℝ) (inside : ((t : R) → κ t) → ℝ)
    (outside : Rest κ r → ℝ) :
    (∑ x : ((t : R) → κ t),
      (∏ t : R, weight t (x t)) * inside x * outside (fun t => x t.val)) =
    ∑ y : Rest κ r, (∏ t : {t : R // t ≠ r}, weight t.val (y t)) * outside y *
      (∑ v : κ r, weight r v * inside (fill r v y)) := by
  classical
  rw [← (Equiv.piSplitAt r κ).symm.sum_comp,Fintype.sum_prod_type_right]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  have e : (Equiv.piSplitAt r κ).symm (v,y) = fill r v y := by
    ext t
    rw [Equiv.piSplitAt_symm_apply,fill]
  have z : (fun t : {t : R // t ≠ r} => fill r v y t.val) = y := by
    funext t
    simp [fill,t.property]
  rw [e,z,← mul_prod_erase _ (fun t => weight t (fill r v y t)) (mem_univ r)]
  rw [prod_subtype (p:=fun t => t ≠ r) (univ.erase r) (fun t => by simp)]
  have eq : (∏ t : {t : R // t ≠ r}, weight t.val (fill r v y t.val)) =
      ∏ t : {t : R // t ≠ r}, weight t.val (y t) := by
    exact prod_congr rfl fun t _ => by simp [fill,t.property]
  rw [eq, show fill r v y r = v by simp [fill]]
  ring

end

end ReticulationMoments.Proof
