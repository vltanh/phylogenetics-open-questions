module
public import HomologyChoice.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace HomologyChoice
open Finset
open scoped Classical

theorem bit_laws (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    law bitCost ∧ law (leftGain t) ∧ law (rightGain t) := by
  have cost (x : Bool × Bool) : 0 ≤ bitCost x := by
    rcases x with ⟨u, v⟩
    cases u <;> cases v <;> norm_num [bitCost]
  have gain (v : Bool) : 0 ≤ ratio t v := by
    cases v <;> simp only [ratio, Bool.false_eq_true, ite_false, ite_true] <;>
      linarith [ht.1, ht.2]
  refine ⟨⟨cost, ?_⟩, ⟨fun x => mul_nonneg (cost x) (gain x.1), ?_⟩,
    ⟨fun x => mul_nonneg (cost x) (gain x.2), ?_⟩⟩
  all_goals norm_num [Fintype.sum_prod_type, bitCost, leftGain, rightGain, ratio]
  all_goals ring

theorem blend_value (t : ℝ) :
    rule blend ∧ mean bitCost blend = 1/20 ∧
      mean (leftGain t) blend = (2+19*t)/40 ∧ mean (rightGain t) blend = (2+19*t)/40 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨u, v⟩
    cases u <;> cases v <;> norm_num [blend]
  all_goals norm_num [mean, Fintype.sum_prod_type, blend, bitCost, leftGain, rightGain, ratio]
  all_goals ring

theorem blend_bound (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (f : Bool × Bool → ℝ) (hf : rule f) (size : mean bitCost f ≤ 1/20) :
    min (mean (leftGain t) f) (mean (rightGain t) f) ≤ (2+19*t)/40 := by
  have avg : (mean (leftGain t) f + mean (rightGain t) f) / 2 =
      (1+9*t) * mean bitCost f + t * (f (true,true) - 361*f (false,false)) / 40 := by
    norm_num [mean, Fintype.sum_prod_type, leftGain, rightGain, bitCost, ratio]
    ring
  have cap : f (true,true) - 361*f (false,false) ≤ 1 := by
    linarith [(hf (true,true)).2, (hf (false,false)).1]
  have base : 0 ≤ 1+9*t := by linarith [ht.1]
  have upper : (mean (leftGain t) f + mean (rightGain t) f) / 2 ≤ (2+19*t)/40 := by
    rw [avg]
    linarith only [mul_le_mul_of_nonneg_left size base, mul_le_mul_of_nonneg_left cap ht.1]
  linarith only [upper, min_le_left (mean (leftGain t) f) (mean (rightGain t) f),
    min_le_right (mean (leftGain t) f) (mean (rightGain t) f)]

theorem oracle (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (∃ f, rule f ∧ mean bitCost f = 1/20 ∧ mean (leftGain t) f = (1+19*t)/20) ∧
    (∃ f, rule f ∧ mean bitCost f = 1/20 ∧ mean (rightGain t) f = (1+19*t)/20) ∧
    ∀ f, rule f → mean bitCost f ≤ 1/20 →
      max (mean (leftGain t) f) (mean (rightGain t) f) ≤ (1+19*t)/20 := by
  have accept (v : Bool × Bool → Bool) : rule (fun x => if v x then 1 else 0) := by
    intro x
    by_cases h : v x = true <;> simp [h]
  refine ⟨⟨_, accept Prod.fst, ?_, ?_⟩, ⟨_, accept Prod.snd, ?_, ?_⟩, ?_⟩
  · norm_num [mean, Fintype.sum_prod_type, bitCost]
  · norm_num [mean, Fintype.sum_prod_type, bitCost, leftGain, ratio]
    ring
  · norm_num [mean, Fintype.sum_prod_type, bitCost]
  · norm_num [mean, Fintype.sum_prod_type, bitCost, rightGain, ratio]
    ring
  intro f hf size
  have cap (v : Bool × Bool → Bool) :
      mean (fun x => bitCost x * ratio t (v x)) f ≤ (1+19*t)/20 := by
    calc
      _ ≤ (1+19*t) * mean bitCost f := by
        unfold mean
        rw [mul_sum]
        apply sum_le_sum
        intro x _
        have cmp : ratio t (v x) ≤ 1+19*t := by
          unfold ratio
          split <;> linarith [ht.1]
        rw [← mul_assoc (1+19*t), mul_comm (1+19*t)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left cmp ((bit_laws t ht).1.1 x)) (hf x).1
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_left size (show 0 ≤ 1+19*t by linarith [ht.1])]
  exact max_le (cap Prod.fst) (cap Prod.snd)

end HomologyChoice
