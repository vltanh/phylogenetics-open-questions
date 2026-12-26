module
public import DriftDistance.Choice
@[expose] public noncomputable section
namespace DriftDistance
open Finset

theorem limit_policy (q : Policy) (hq : Stochastic q) (hit : Bool) :
    payout q 3 hit + payout q 2 hit ≤ (limitSum hit : ℝ) := by
  unfold payout limitSum
  push_cast
  rw [←sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [←sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  rw [←sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  let v : Trial := ⟨x,y,z⟩
  rw [←sum_add_distrib]
  calc
    _ ≤ ∑ i, q v i * (jointMax v hit:ℝ) / 3 := by
      refine sum_le_sum fun i _ => ?_
      rw [←add_div,←mul_add]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply mul_le_mul_of_nonneg_left _ (hq.1 v i)
      have h : reward 3 hit v i + reward 2 hit v i ≤ jointMax v hit := by
        fin_cases i
        · exact le_max_left _ _
        · exact (le_max_left _ _).trans (le_max_right _ _)
        exact (le_max_right _ _).trans (le_max_right _ _)
      exact_mod_cast h
    _ = _ := by rw [←sum_div,←sum_mul,hq.2,one_mul]

theorem no_uniform_rule (q : Policy) (hq : Stochastic q) (hit : Bool) :
    payout q 3 hit + (margin hit:ℝ)/2 ≤ benchmark hit 3 chordOut ∨
    payout q 2 hit + (margin hit:ℝ)/2 ≤ benchmark hit 2 kurOut := by
  have e := congrArg (fun t : ℚ => (t:ℝ)) (benchmark_gap hit)
  simp only [Rat.cast_add] at e
  have u := limit_policy q hq hit
  by_contra! h
  linarith [h.1,h.2]
end DriftDistance
