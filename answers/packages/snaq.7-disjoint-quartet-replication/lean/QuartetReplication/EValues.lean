module

public import QuartetReplication.Decision

@[expose] public section

open Finset Real
open scoped Classical

namespace QuartetReplication

variable {I K Ω : Type*} [finiteI : Fintype I] [finiteK : Fintype K] [finiteΩ : Fintype Ω]

omit finiteI in
theorem marginal_ratio (p : Ω → ℝ) (Y : I → Ω → K) (q r : I → K → ℝ)
    (hr : ∀ i x, 0 < r i x) (hY : ∀ i x, reportMass p Y i x = r i x)
    (hq : ∀ i, ∑ x, q i x = 1) (i : I) :
    ∑ ω, p ω * (q i (Y i ω) / r i (Y i ω)) = 1 := by
  calc
    _ = ∑ x, reportMass p Y i x * (q i x / r i x) := by
      simp only [reportMass, sum_mul]
      rw [sum_comm (s := (univ : Finset K))]
      refine sum_congr rfl fun ω _ => ?_
      simp [mul_ite, ite_mul]
    _ = ∑ x, q i x := by
      refine sum_congr rfl fun x _ => ?_
      rw [hY, mul_div_cancel₀ _ (hr i x).ne']
    _ = 1 := hq i

theorem exponential_step (p : Ω → ℝ) (Y : I → Ω → K) (w : I → ℝ) (q r : I → K → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hw : ∀ i, 0 ≤ w i) (hws : ∑ i, w i = 1)
    (hr : ∀ i x, 0 < r i x) (hY : ∀ i x, reportMass p Y i x = r i x)
    (hq0 : ∀ i x, 0 < q i x) (hq : ∀ i, ∑ x, q i x = 1) :
    ∑ ω, p ω * exp (contrast w Y q r ω) ≤ 1 := by
  calc
    _ ≤ ∑ ω, p ω * ∑ i, w i * (q i (Y i ω) / r i (Y i ω)) := by
      refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hp ω)
      let z := fun i => q i (Y i ω) / r i (Y i ω)
      have hz (i) : 0 < z i := div_pos (hq0 _ _) (hr _ _)
      have jj := convexOn_exp.map_sum_le (p := fun i => log (z i))
        (fun i _ => hw i) hws (fun _ _ => Set.mem_univ _)
      simpa only [contrast, smul_eq_mul, exp_log (hz _)] using jj
    _ = ∑ i, w i := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      simp_rw [mul_left_comm _ (w i)]
      rw [← mul_sum, marginal_ratio p Y q r hr hY hq, mul_one]
    _ = 1 := hws

omit finiteK finiteΩ in
theorem score_difference (w : I → ℝ) (Y : I → Ω → K)
    (q : List Ω → I → K → ℝ) (r : I → K → ℝ)
    (hq : ∀ h i x, 0 < q h i x) (hr : ∀ i x, 0 < r i x) (h : List Ω) :
    logCapital w Y q r h = predictionScore w Y q h - fitScore w Y r h := by
  induction h with
  | nil => simp [logCapital, predictionScore, fitScore]
  | cons ω h ih =>
    simp only [logCapital, predictionScore, fitScore, ih, contrast,
      log_div (hq _ _ _).ne' (hr _ _).ne', mul_sub, sum_sub_distrib]
    ring

omit finiteI finiteK in
theorem crossing_budget (law : List Ω → Ω → ℝ) (flag : List Ω → Bool)
    (v : List Ω → ℝ) (b : ℝ) (hp : ∀ h ω, 0 ≤ law h ω)
    (hstep : ∀ h, ∑ ω, law h ω * exp (v (ω :: h)) ≤ exp (v h))
    (hflag : ∀ h, flag h = true → b ≤ v h) (n : ℕ) (h : List Ω) :
    crossingMass law flag n h * exp b ≤ exp (v h) := by
  induction n generalizing h with
  | zero =>
    rw [crossingMass]
    split
    · rename_i hf
      rw [one_mul, exp_le_exp]
      exact hflag h hf
    · rw [zero_mul]
      exact (exp_pos _).le
  | succ n ih =>
    rw [crossingMass]
    split
    · rename_i hf
      rw [one_mul, exp_le_exp]
      exact hflag h hf
    rw [sum_mul]
    refine le_trans (sum_le_sum ?_) (hstep h)
    intro ω _
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih _) (hp h ω)

end QuartetReplication
