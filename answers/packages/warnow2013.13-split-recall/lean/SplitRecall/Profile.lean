module

public import SplitRecall.Blocks
public import SplitRecall.Binary

open scoped Classical

@[expose] public section

namespace SplitRecall

open Finset Real

variable {A B C I : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype I]
variable {p q : A → ℝ} {K L : I → A → ℝ} {u v : I → ℝ} {pi : A → ℝ} {P : A → A → ℝ}


private theorem mean_sq (hp : validLaw p) (f : A → ℝ) :
    avg p f ^ 2 ≤ avg p (fun x => f x ^ 2) := by
  let m := avg p f
  have a : avg p (fun x => (2*m) * f x - m^2) ≤ avg p (fun x => f x ^ 2) := by
    apply avg_le hp
    intro x; nlinarith [sq_nonneg (f x - m)]
  rw [avg_sub,avg_mul,avg_const hp] at a
  unfold m at a
  linarith

variable {t : ℝ}

theorem strong_step (ht : 0 < t) (u : t < 1) {T : Bool → B → ℝ}
    (h : ∀ x, validLaw (T x)) :
    info uniformBit (step (cfn t) T) ≤
      t^2 * (info uniformBit T - ((1-t^2)/12) * (info uniformBit T)^2) := by
  have st := cfn_stationary ht u
  have v := mix_valid st.2.1 h
  let f (z : B) := relEntropy (posterior uniformBit T z) uniformBit
  rw [info_reverse st (step_valid st h),info_reverse st h,mix_stationary st]
  refine le_trans (b := avg (mix uniformBit T) (fun z =>
      t^2 * (f z - ((1-t^2)/12) * (f z)^2))) ?_ ?_
  · apply sum_le_sum
    intro z _
    rcases (v.1 z).eq_or_lt with e|a
    · rw [← e,zero_mul,zero_mul]
    dsimp only
    rw [posterior_step st]
    exact mul_le_mul_of_nonneg_left
      (binary_sharp ht u _ (posterior_valid st.2.1 h a)) a.le
  rw [avg_mul,avg_sub,avg_mul]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (mean_sq v f) (by nlinarith)) _) (sq_nonneg _)

private theorem advance {w c D L I J : ℝ}
    (hw : 0 ≤ w) (hc : 0 ≤ c) (hd : 0 ≤ D) (hl : 0 ≤ L) (hi : 0 ≤ I)
    (h : I * D ≤ L) (step : J ≤ w * (I-c*I^2)) : J * (D + c*L) ≤ L*w := by
  have t := mul_le_mul_of_nonneg_right step (show 0 ≤ D + c*L by positivity)
  have e : J * (D + c*L) * (1 + c*I) ≤ w * I * (D + c*L) := by
    have a := mul_le_mul_of_nonneg_right t (show 0 ≤ 1+c*I by positivity)
    have b : 0 ≤ w * I * (D+c*L) * (c*I)^2 := by positivity
    linarith only [a,b]
  apply le_of_mul_le_mul_right _ (show 0 < 1+c*I by positivity)
  linarith only [e,mul_le_mul_of_nonneg_left h hw]

theorem cfn_profile (ht : 0 < t) (u : t < 1) (h : ℕ) :
    info uniformBit (blockLaw (cfn t) h) *
      (1 + ((1-t^2)/12) * ∑ i ∈ Finset.range h, (2*t^2)^i) ≤ (2*t^2)^h := by
  have st := cfn_stationary ht u
  have c : 0 ≤ (1-t^2)/12 := by nlinarith
  induction h with
  | zero =>
    have b := block_info st (sq_nonneg t) (binary_contract ht u) 0
    have z : entropy uniformBit ≤ 1 := by
      have a := log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      simp [entropy,uniformBit]
      linarith
    simpa using b.trans (by simpa using z : entropy uniformBit * (2*t^2)^0 ≤ 1)
  | succ h ih =>
    let T := blockLaw (cfn t) h
    have valid : ∀ x, validLaw (T x) := block_valid st h
    have zero : 0 ≤ info uniformBit T :=
      sum_nonneg (s := univ) fun x _ => mul_nonneg (st.2.1.1 x)
        (kl_nonneg (valid x) (mix_valid st.2.1 valid) (support_stationary st valid x))
    rw [sum_range_succ,mul_add ((1-t^2)/12),← add_assoc,pow_succ (2*t^2) h]
    refine advance (by positivity) c (by positivity) (by positivity) zero ih ?_
    linarith only [block_step st h,strong_step ht u valid]

end SplitRecall
