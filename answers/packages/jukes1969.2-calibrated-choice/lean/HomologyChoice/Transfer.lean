module
public import HomologyChoice.Menus
import Mathlib.Tactic
@[expose] public noncomputable section
namespace HomologyChoice
open Finset
open scoped Classical

variable {I X : Type} [Fintype I] [Fintype X]

private theorem shift (w a b : I → ℝ) (hw : law w) (e : ℝ) (h : ∀ i, a i ≤ b i + e) :
    mean w a ≤ mean w b + e := by
  calc
    _ ≤ ∑ i, w i * (b i + e) := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw.1 i)
    _ = _ := by simp only [mul_add,sum_add_distrib,← sum_mul,hw.2,one_mul,mean]

theorem transfer (c h C H : I → ℝ) (d k D K : X → ℝ) (δ ρ η b : ℝ)
    (base : dominates c h d k δ) (hb : 0 < b) (hr : 0 ≤ ρ)
    (free : ∃ i, C i = 0 ∧ H i = 0)
    (cost : ∀ i, C i ≤ c i + ρ) (cost' : ∀ x, d x ≤ D x + ρ)
    (gain : ∀ i, h i ≤ H i + η) (gain' : ∀ x, K x ≤ k x + η)
    (w : X → ℝ) (hw : law w) (budget : mean w D ≤ b) :
    ∃ z, law z ∧ mean z C ≤ b ∧
      b/(b+2*ρ) * (mean w K - δ - 2*η) ≤ mean z H := by
  obtain ⟨v,hv,cheap,good⟩ := base w hw
  have cv : mean v C ≤ b+2*ρ := by
    linarith only [budget,cheap,shift v C c hv ρ cost,shift w d D hw ρ cost']
  have gv : mean w K - δ - 2*η ≤ mean v H := by
    linarith only [good,shift v h H hv η gain,shift w K k hw η gain']
  let a := b/(b+2*ρ)
  have den : 0 < b+2*ρ := by linarith
  have ha : 0 ≤ a := div_nonneg hb.le den.le
  have cap : a ≤ 1 := (div_le_one den).mpr (by linarith)
  obtain ⟨i,ci,hi⟩ := free
  let z := fun j => a*v j + (if j=i then 1-a else 0)
  have formula (f : I → ℝ) (zero : f i = 0) : mean z f = a*mean v f := by
    simp [mean,z,add_mul,sum_add_distrib,mul_assoc,ite_mul,zero,mul_sum]
  refine ⟨z,⟨fun j => add_nonneg (mul_nonneg ha (hv.1 j))
    (ite_nonneg (sub_nonneg.mpr cap) le_rfl),?_⟩,?_,?_⟩
  · simp [z,sum_add_distrib,← mul_sum,hv.2]
  · rw [formula C ci]
    exact (mul_le_mul_of_nonneg_left cv ha).trans (div_mul_cancel₀ b den.ne').le
  · rw [formula H hi]
    exact mul_le_mul_of_nonneg_left gv ha

end HomologyChoice
