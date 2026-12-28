module

public import RateThreshold.HighDefs

@[expose] public section
namespace RateThreshold
open Finset

theorem total_pairs (w : (Fin 4 → Bool) → ℝ) (p : ℝ)
    (h : ∀ i j : Fin 4, i < j →
      (∑ s, w s * (if s i ∧ s j then 1 else 0)) ≤ p^2) :
    (∑ s, w s * survivingPairs s) ≤ 6*p^2 := by
  unfold survivingPairs
  simp only [mul_sum]
  rw [sum_comm]
  have e : (∑ i : Fin 4, ∑ j : Fin 4, if i < j then p^2 else 0) = 6*p^2 := by
    norm_num [Fin.sum_univ_succ]; ring
  rw [← e]
  apply sum_le_sum
  intro i _
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  by_cases lt : i < j
  · simpa [lt] using h i j lt
  · simp [lt]

theorem reset_bound (w f : (Fin 4 → Bool) → ℝ) (K p : ℝ)
    (hw : ∀ s, 0 ≤ w s) (one : ∑ s, w s = 1)
    (hk : K ∈ Set.Icc (0:ℝ) 1) (hf : ∀ s, f s ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i j : Fin 4, i < j →
      (∑ s, w s * (if s i ∧ s j then 1 else 0)) ≤ p^2)
    (fresh : ∀ s, survivingPairs s < 1 → f s = K) :
    Near K (6*p^2) (∑ s, w s * f s) := by
  have shift : (∑ s, w s * f s) - K = ∑ s, w s * (f s-K) := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,one,one_mul]
  unfold Near
  rw [shift]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (total_pairs w p h))
  apply sum_le_sum
  intro s _
  rw [abs_mul,abs_of_nonneg (hw s)]
  apply mul_le_mul_of_nonneg_left _ (hw s)
  by_cases many : survivingPairs s < 1
  · rw [fresh s many,sub_self,abs_zero]
    unfold survivingPairs
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => by split <;> norm_num
  · apply le_trans _ (le_of_not_gt many)
    rw [abs_le]
    constructor <;> linarith [hk.1,hk.2,(hf s).1,(hf s).2]

theorem cutoff (ρ t : ℝ) (h : Real.log 1920 < 2*ρ*t) :
    15*(6*Real.exp (-(ρ*t))^2) < 3/64 := by
  have a := Real.exp_lt_exp.mpr h
  rw [Real.exp_log (by norm_num)] at a
  rw [Real.exp_neg,inv_pow,← Real.exp_natCast_mul,Nat.cast_ofNat,← mul_assoc]
  field_simp
  linarith

end RateThreshold
