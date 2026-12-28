import QuartetSampling.Main

namespace QuartetSampling

/-- The elementary analytic conversion from an avoidance bound to a sample bound. -/
theorem avoidance_log_budget {K C q : ℝ} {m : ℕ}
    (hK : 0 < K) (hC : 0 < C) (hq : 0 < q) (hq1 : q < 1)
    (h : K*q^m ≤ C) : Real.log (K/C) / (-Real.log q) ≤ (m : ℝ) := by
  have hlog := Real.log_le_log (mul_pos hK (pow_pos hq m)) h
  rw [Real.log_mul (ne_of_gt hK) (pow_ne_zero _ (ne_of_gt hq)),Real.log_pow] at hlog
  apply (div_le_iff₀ (neg_pos.mpr (Real.log_neg hq hq1))).mpr
  rw [Real.log_div (ne_of_gt hK) (ne_of_gt hC)]
  nlinarith

theorem log_avoidance_le_twice {p : ℝ} (hp : 0 ≤ p) (hp2 : p ≤ 1/2) :
    -Real.log (1-p) ≤ 2*p := by
  have hq : 0 < 1-p := by linarith
  have hh := Real.one_sub_inv_le_log_of_pos hq
  have hi : (1-p)⁻¹ ≤ 1+2*p := by
    rw [←one_div]
    apply (div_le_iff₀ hq).mpr
    nlinarith [mul_nonneg hp (show 0 ≤ 1-2*p by linarith)]
  linarith

/-- Explicit logarithmic sample lower bound. This is the finite quantitative statement
behind the `n^3 log n` rate, with all constants displayed. -/
theorem necessary_logarithmic_budget {k m : ℕ} (hk : 2 ≤ k)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ < (2:ℝ)/3)
    (dec : (Fin m → Query k) → SampleData k m → Configuration k → ℝ)
    (hd : ∀ s, Decoder (dec s)) (hsuccess : averageError dec ≤ δ) :
    let p : ℝ := ((3*k-3 : ℕ) : ℝ) / ((3*k).choose 4 : ℝ)
    let C : ℝ := 3*δ/(2-3*δ)
    Real.log ((k:ℝ)/C) / (-Real.log (1-p)) ≤ (m:ℝ) ∧
    Real.log ((k:ℝ)/C) / (2*p) ≤ (m:ℝ) := by
  let p : ℝ := ((3*k-3 : ℕ) : ℝ) / ((3*k).choose 4 : ℝ)
  let C : ℝ := 3*δ/(2-3*δ)
  have hK : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hC : 0 < C := by dsimp [C]; apply div_pos <;> linarith
  have hN : 0 < ((3*k).choose 4 : ℝ) := by
    exact_mod_cast Nat.choose_pos (show 4 ≤ 3*k by omega)
  have hp0 : 0 < p := by
    dsimp [p]
    apply div_pos _ hN
    exact_mod_cast (show 0 < 3*k-3 by omega)
  have hp2 : p ≤ 1/2 := by
    have hh := witness_at_most_half hk
    rw [card_queries] at hh
    apply (div_le_iff₀ hN).mpr
    nlinarith
  have hq0 : 0 < 1-p := by linarith
  have hq1 : 1-p < 1 := by linarith
  have havoid := necessary_quartet_budget hk δ hδ dec hd hsuccess
  have hmain : Real.log ((k:ℝ)/C) / (-Real.log (1-p)) ≤ (m:ℝ) :=
    avoidance_log_budget hK hC hq0 hq1 havoid
  refine ⟨hmain,?_⟩
  have hlogpos : 0 < -Real.log (1-p) := neg_pos.mpr (Real.log_neg hq0 hq1)
  have hmul := (div_le_iff₀ hlogpos).mp hmain
  have htwice := log_avoidance_le_twice (le_of_lt hp0) hp2
  have hm : (0:ℝ) ≤ (m:ℝ) := by positivity
  have hmulbound := mul_le_mul_of_nonneg_left htwice hm
  apply (div_le_iff₀ (by linarith : 0 < 2*p)).mpr
  exact hmul.trans hmulbound

end QuartetSampling
