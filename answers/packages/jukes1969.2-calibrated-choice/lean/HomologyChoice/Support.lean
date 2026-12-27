module
public import HomologyChoice.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace HomologyChoice
open Finset
open scoped Classical

variable {I : Type} [Fintype I]

theorem supporting (c h : I → ℝ) (b v : ℝ) (hb : rival c h b v) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ i, h i ≤ v + r * (c i-b) := by
  let S := univ.filter fun j => b < c j ∧ v < h j
  let slope := fun j => (h j-v) / (c j-b)
  by_cases existsHigh : S.Nonempty
  · obtain ⟨j,hj,top⟩ := S.exists_max_image slope existsHigh
    obtain ⟨cj,hjv⟩ := (mem_filter.mp hj).2
    have pos : 0 < slope j := div_pos (sub_pos.mpr hjv) (sub_pos.mpr cj)
    refine ⟨slope j,pos.le,?_⟩
    intro i
    rcases lt_or_ge (c i) b with cheap | large
    · unfold slope
      rw [← sub_le_iff_le_add', div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr cj)]
      linarith only [hb.2 i j cheap cj]
    rcases le_or_gt (h i) v with low | high
    · exact low.trans (le_add_of_nonneg_right (mul_nonneg pos.le (sub_nonneg.mpr large)))
    have ci : b < c i := lt_of_not_ge fun le => high.not_ge (hb.1 i le)
    have best := top i (mem_filter.mpr ⟨mem_univ i,ci,high⟩)
    exact sub_le_iff_le_add'.mp ((div_le_iff₀ (sub_pos.mpr ci)).mp best)
  refine ⟨0,le_rfl,?_⟩
  intro i
  rw [zero_mul, add_zero]
  by_contra! high
  have ci : b < c i := lt_of_not_ge fun le => high.not_ge (hb.1 i le)
  exact existsHigh ⟨i,mem_filter.mpr ⟨mem_univ i,ci,high⟩⟩

theorem upper (c h : I → ℝ) (b v r : ℝ) (hr : 0 ≤ r)
    (line : ∀ i, h i ≤ v + r * (c i-b)) :
    ceilingAt c h b v := by
  intro w hw cost
  calc
    mean w h ≤ ∑ i, w i * (v + r * (c i-b)) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (line i) (hw.1 i)
    _ = ∑ i, (w i * v + r * (w i * c i - w i * b)) := by
      apply sum_congr rfl
      intro i _
      ring
    _ = v + r * (mean w c - b) := by
      rw [sum_add_distrib, ← sum_mul, ← mul_sum, sum_sub_distrib, ← sum_mul, hw.2,
        one_mul, one_mul, mean]
    _ ≤ v := add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hr (sub_nonpos.mpr cost))

end HomologyChoice
