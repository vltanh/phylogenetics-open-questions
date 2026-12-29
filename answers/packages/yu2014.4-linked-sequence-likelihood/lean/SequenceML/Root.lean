module

public import SequenceML.Integrate

set_option autoImplicit false

@[expose] public section

namespace SequenceML
noncomputable section
open Finset
open scoped Classical

variable {n s : ℕ} {P : Type}


lemma rate_neg (c : Clock) (r : Alignment n s) {F : Forest n} (h : count F ≠ 0) :
    -((hazard c r F:ℝ)/c.D) < 0 := by
  have p : 0 < c.D := c.pos
  have q : 0 < count F := Nat.pos_of_ne_zero h
  unfold hazard
  apply neg_neg_of_pos
  positivity

lemma root_option (c : Clock) (W : Alignment n s → ℝ)
    (F : Forest n) (tr : Trace n) (h : count F ≠ 0) :
    (∫ u : ℝ in Set.Ioi 0, survival F u * (∑ r, W r * moment r (segment c F u tr))) =
    ∑ r, ((c.D:ℝ)/hazard c r F) * W r * moment r tr := by
  simp_rw [step_sum]
  rw [MeasureTheory.integral_finsetSum]
  · refine sum_congr rfl fun r _ => ?_
    rw [MeasureTheory.integral_mul_const,MeasureTheory.integral_mul_const,
      integral_exp_mul_Ioi (rate_neg c r h)]
    simp
  intro r _
  exact ((integrableOn_exp_mul_Ioi (rate_neg c r h) 0).integrable.mul_const _).mul_const _

/-- `thm:root` Above the species root the entire waiting time is integrated with a rational factor at each merger. -/
theorem Proof.root_transfer {n s : ℕ} (c : Clock) (o : Alignment n s)
    (k : ℕ) (F : Forest n) (tr : Trace n) :
    ancestral c o k F tr =
      ∑ r, ((linearWeight o r * rootFactor c r k F : ℚ) : ℝ) * moment r tr := by
  induction k generalizing F tr with
  | zero => simp [ancestral,Proof.trace_likelihood,rootFactor]
  | succ k ih =>
    by_cases h : count F = 0
    · simp [ancestral,Proof.trace_likelihood,rootFactor,h]
    rw [ancestral,ite_eq_right h]
    simp only [rootFactor,h,↓reduceIte,Rat.cast_mul,Rat.cast_list_sum,List.map_map,
      Function.comp_def,←List.sum_map_mul_left,←List.sum_map_mul_right]
    rw [←list_sum]
    apply congrArg List.sum
    refine List.map_congr_left fun G _ => ?_
    simp_rw [ih]
    rw [root_option _ _ _ _ h]
    refine sum_congr rfl fun r _ => ?_
    push_cast
    ring

end
end SequenceML
