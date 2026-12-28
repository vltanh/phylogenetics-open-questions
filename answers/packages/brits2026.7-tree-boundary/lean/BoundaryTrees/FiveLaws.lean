module

public import BoundaryTrees.FiveLayout
public import BoundaryTrees.Faces

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section
open Finset

variable {D : Law} {a t : ℝ}

lemma half_ok (D : Law) : D.accepts half := by
  refine ⟨⟨⟨by simp [half],fun h => ?_⟩,fun h => ?_,?_,?_⟩,fun _ h n => ?_⟩
  · unfold half;split <;> norm_num
  · unfold half;split <;> norm_num
  · cases D.model with
    | JC => exact fun _ _ h k => by simp [half,h,k]
    | K2P => exact fun _ _ h k => by simp [half,upper_ne h,upper_ne k]
    | K3P => exact trivial
  · intro h j k n m p _ _ _
    norm_num [half,n,m,p]
  norm_num [half,n]

lemma kim_pos (u : 0 < a) (v : 0 < t) : positiveNormalized (kim a t) := by
  refine ⟨by simp [kim],fun h => ?_⟩
  unfold kim;split_ifs <;> positivity

lemma kim_ok (z : D.strict = false) (m : D.model ≠ .JC)
    (u : 0 < a) (v : 0 < t) (i : a ≤ 1) (j : t ≤ 1) (k : a*a ≤ t) :
    D.accepts (kim a t) := by
  have b : 2*a ≤ 1+t := by nlinarith [sq_nonneg (a-1)]
  have p : a*t ≤ a := mul_le_of_le_one_right u.le j
  refine ⟨⟨kim_pos u v,fun h => ?_,?_,?_⟩,by simp [z]⟩
  · unfold kim;split_ifs <;> first | exact le_rfl | assumption
  · revert m
    cases D.model with
    | JC => exact fun h => False.elim (h rfl)
    | K3P => exact fun _ => trivial
    | K2P =>
      have e (x : Character) (y : upperKimura x) : kim a t x = a := by
        rw [kim,ite_eq_right (upper_ne y),ite_eq_right (by rcases y with rfl | rfl <;> decide :
          x ≠ ((0,1) : Character))]
      exact fun _ _ _ x y => (e _ x).trans (e _ y).symm
  intro h q r hn qn rn hq hr qr
  have o : ((0,1) : Character) ≠ 0 := by decide
  have c := char_cases h q r _ hn qn rn hq hr qr o
  rcases c with f|f|f
  · rw [kim,kim,kim,ite_eq_right hn,ite_eq_right qn,ite_eq_right rn,ite_eq_left f.symm,
      ite_eq_right (f ▸ hq.symm : q ≠ ((0,1) : Character)),
      ite_eq_right (f ▸ hr.symm : r ≠ ((0,1) : Character))]
    exact ⟨by linarith,fun _ => k⟩
  · have a₁ : h ≠ ((0,1) : Character) := fun y => hq (y.trans f)
    have a₂ : r ≠ ((0,1) : Character) := fun y => qr (y.trans f).symm
    simp only [kim,hn,o,rn,a₁,a₂,f.symm,ite_false,ite_true]
    exact ⟨by linarith,fun _ => (mul_comm t a) ▸ p⟩
  have a₁ : h ≠ ((0,1) : Character) := fun y => hr (y.trans f)
  have a₂ : q ≠ ((0,1) : Character) := fun y => qr (y.trans f)
  simp only [kim,hn,qn,o,a₁,a₂,f.symm,ite_false,ite_true]
  exact ⟨by linarith,fun _ => p⟩

lemma half_channels (D : Law) (F : Finset (Finset Taxon)) :
    D.channels F (halfOn F) := by
  intro s
  by_cases h : s ∈ F
  · simpa [halfOn,h,Law.admits] using half_ok D
  simp [halfOn,h,Law.admits]

end
end BoundaryTrees
