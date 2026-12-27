module
public import HomologyChoice.Menus
import Mathlib.Tactic
@[expose] public noncomputable section
namespace HomologyChoice
open Finset
open scoped Classical

variable {I X : Type} [Fintype I] [Fintype X]

theorem edge (c h : I → ℝ) (b : ℝ) (i j : I)
    (left : c i < b) (right : b < c j) (up : h i ≤ h j)
    (support : ∀ k, (c j-c i)*(h k-h i) ≤ (h j-h i)*(c k-c i)) :
    let v := ((c j-b)*h i + (b-c i)*h j)/(c j-c i)
    pair c h b v ∧ ceilingAt c h b v := by
  intro v
  have pos := sub_pos.mpr (left.trans right)
  have wt : (b-c i)/(c j-c i) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr left.le) pos.le,
      (div_le_one pos).mpr (sub_le_sub right.le le_rfl)⟩
  refine ⟨⟨i,j,_,wt,le_of_eq ?_,?_⟩,?_⟩
  · field_simp
    ring
  · unfold v
    field_simp
    ring
  apply upper c h b v ((h j-h i)/(c j-c i)) (div_nonneg (sub_nonneg.mpr up) pos.le)
  intro k
  unfold v
  field_simp
  linarith only [support k]

theorem sharp_gap (c h : I → ℝ) (d k : X → ℝ) (δ : ℝ)
    (free : ∃ i, c i = 0) (nn : ∀ x, 0 ≤ d x)
    (cover : ∀ x, ∃ v, pair c h (d x) v ∧ k x ≤ v+δ)
    (x : X) (tight : ceilingAt c h (d x) (k x-δ)) :
    ∀ ε, dominates c h d k ε ↔ δ ≤ ε := by
  intro ε
  rw [compare_pure c h d k ε free nn]
  constructor
  · intro all
    obtain ⟨v,w,hv⟩ := all x
    obtain ⟨a,ha,cost,gain⟩ := attainable c h _ _ w
    linarith only [hv,gain,tight a ha cost]
  · intro big y
    obtain ⟨v,w,hv⟩ := cover y
    exact ⟨v,w,by linarith⟩

end HomologyChoice
