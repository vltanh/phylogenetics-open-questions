module
public import HomologyChoice.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace HomologyChoice
open Finset
open scoped Classical

variable {I : Type} [Fintype I]

theorem joint_worst (d : I → ℝ) :
    ∃ a, rule a ∧ (∀ i, a i = 0 ∨ a i = 1) ∧
      mean a d = (∑ i, min (d i) 0) ∧ mean (fun i => 1-a i) d = (∑ i, max (d i) 0) ∧
      ∀ b, rule b → mean a d ≤ mean b d ∧
        mean (fun i => 1-b i) d ≤ mean (fun i => 1-a i) d := by
  let a := fun i => if d i < 0 then (1:ℝ) else 0
  refine ⟨a,?_,?_,?_,?_,?_⟩
  · intro i
    unfold a
    split <;> simp
  · intro i
    unfold a
    split <;> simp
  · apply sum_congr rfl
    intro i _
    by_cases h : d i < 0
    · simp [a,h,min_eq_left h.le]
    · simp [a,h,min_eq_right (le_of_not_gt h)]
  · apply sum_congr rfl
    intro i _
    by_cases h : d i < 0
    · simp [a,h,max_eq_right h.le]
    · simp [a,h,max_eq_left (le_of_not_gt h)]
  intro b hb
  have point (i : I) : a i*d i ≤ b i*d i := by
    unfold a
    split
    next h => exact mul_le_mul_of_nonpos_right (hb i).2 h.le
    next h => exact mul_le_mul_of_nonneg_right (hb i).1 (le_of_not_gt h)
  exact ⟨sum_le_sum fun i _ => point i, sum_le_sum fun i _ => by linarith only [point i]⟩

theorem completion (d : I → ℝ) (T F : ℝ) :
    (∀ b, rule b → 0 ≤ T + mean b d ∧ F + mean (fun i => 1-b i) d ≤ 0) ↔
    0 ≤ T + (∑ i, min (d i) 0) ∧ F + (∑ i, max (d i) 0) ≤ 0 := by
  obtain ⟨a,ok,_,lo,hi,h⟩ := joint_worst d
  rw [← lo,← hi]
  exact ⟨fun good => good a ok,fun ⟨t,f⟩ b hb =>
    ⟨t.trans (add_le_add_right (h b hb).1 _), (add_le_add_right (h b hb).2 _).trans f⟩⟩

theorem fraction_ratio (q F T : ℝ) (mass : 0 < F+T) :
    ffrac q F T ↔ F/(F+T) ≤ q := by
  rw [div_le_iff₀ mass]
  unfold ffrac
  constructor <;> intro h <;> linarith

theorem fraction_cost (q : ℝ) (w F T : I → ℝ) :
    ffrac q (mean w F) (mean w T) ↔ mean w (fun i => (1-q)*F i - q*T i) ≤ 0 := by
  unfold ffrac mean
  simp only [mul_sub, sum_sub_distrib, mul_left_comm (w _) q,
    mul_left_comm (w _) (1-q), ← mul_sum, sub_nonpos]

end HomologyChoice
