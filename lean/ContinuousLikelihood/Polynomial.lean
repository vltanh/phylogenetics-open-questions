module

public import ContinuousLikelihood.Recovery

@[expose] public noncomputable section

namespace ContinuousLikelihood

private theorem log_succ_le {x : ℝ} (hx : 0 < x) : Real.log (x + 1) ≤ 2 * Real.sqrt x := by
  have hs : x + 1 ≤ (1 + Real.sqrt x) ^ 2 := by
    nlinarith only [Real.sq_sqrt hx.le, Real.sqrt_nonneg x]
  calc
    _ ≤ Real.log ((1 + Real.sqrt x) ^ 2) := Real.log_le_log (by positivity) hs
    _ = 2 * Real.log (1 + Real.sqrt x) := by rw [Real.log_pow]; norm_num
    _ ≤ _ := by
      linarith only [Real.log_le_sub_one_of_pos (show 0 < 1 + Real.sqrt x by positivity)]

private theorem log_budget_bound {a j r k : ℕ} {U : ℝ} (ha : 0 < a) (hk : 0 < (k : ℝ))
    (h1 : 1 ≤ U) (haU : Real.log a ≤ U) (hd : (j : ℝ) * r ≤ U)
    (hs : 1 ≤ Real.sqrt k) :
    Real.log ((k : ℝ) * budget a j r k) ≤ 5 * U * Real.sqrt k := by
  have hl := log_succ_le hk
  have hlk := (Real.log_le_log hk (show (k : ℝ) ≤ k + 1 by linarith)).trans hl
  have term : (j : ℝ) * r * Real.log ((k : ℝ) + 1) ≤ U * (2 * Real.sqrt k) :=
    (mul_le_mul_of_nonneg_left hl (by positivity)).trans
      (mul_le_mul_of_nonneg_right hd (by positivity))
  have hU := le_mul_of_one_le_right (zero_le_one.trans h1) hs
  have hroot := le_mul_of_one_le_left (Real.sqrt_nonneg k) h1
  simp only [budget, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  rw [Real.log_mul hk.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Nat.cast_mul]
  linarith only [hlk, haU, term, hU, hroot]

/-- Polynomially bounded search entropy and inverse gap give a polynomial number of sites.  Paper `lem:budget`. -/
theorem polynomial_budget (a j r k : ℕ) (δ U : ℝ) (ha : 0 < a) (hk : 0 < k)
    (h1 : 1 ≤ U) (haU : Real.log a ≤ U) (hd : (j : ℝ) * r ≤ U)
    (hδ : 1 ≤ U * δ ^ 2) (hkU : (32 * U ^ 2) ^ 2 ≤ k) :
    let N := (budget a j r k : ℝ)
    let W := (j : ℝ) * r + Real.log (k * N)
    W / k + scale j r k ≤ δ ^ 2 / 2 ∧
      N * (Real.exp (-(k : ℝ) * δ ^ 2 / 4) + Real.exp (k * scale j r k - W)) ≤ 2 / k := by
  intro N W
  have kp : (0 : ℝ) < k := by exact_mod_cast hk
  have np : 0 < N := by unfold N budget; positivity
  have root : 32 * U ^ 2 ≤ Real.sqrt k := (Real.le_sqrt (by positivity) kp.le).mpr hkU
  have hs : 1 ≤ Real.sqrt k := le_trans (by nlinarith only [h1]) root
  have hU := le_mul_of_one_le_right (zero_le_one.trans h1) hs
  have hlog : Real.log (k * N) ≤ 5 * U * Real.sqrt k :=
    log_budget_bound ha kp h1 haU hd hs
  have window : W + (j : ℝ) * r ≤ 7 * U * Real.sqrt k := by
    unfold W
    linarith only [hd, hU, hlog]
  have decay : 8 * U * Real.sqrt k ≤ k * δ ^ 2 / 4 := by
    calc
      _ ≤ 8 * U * Real.sqrt k * (U * δ ^ 2) := le_mul_of_one_le_right (by positivity) hδ
      _ = 32 * U ^ 2 * (Real.sqrt k * δ ^ 2 / 4) := by ring
      _ ≤ Real.sqrt k * (Real.sqrt k * δ ^ 2 / 4) :=
        mul_le_mul_of_nonneg_right root (by positivity)
      _ = _ := by rw [← mul_div_assoc, ← mul_assoc, Real.mul_self_sqrt kp.le]
  constructor
  · rw [scale, ← add_div, div_le_iff₀ kp]
    linarith only [window, decay, hU, h1]
  · have factor : N * Real.exp (-Real.log (k * N)) = 1 / k := by
      rw [Real.exp_neg, Real.exp_log (mul_pos kp np)]
      field_simp
    have tail : N * Real.exp (-(k : ℝ) * δ ^ 2 / 4) ≤ 1 / k := by
      refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) np.le) factor.le
      linarith only [hlog, decay, hU, h1]
    have exactWindow : (k : ℝ) * scale j r k - W = -Real.log (k * N) := by
      rw [scale, mul_div_cancel₀ _ kp.ne']
      unfold W
      ring
    rw [mul_add, exactWindow, factor]
    exact (add_le_add tail le_rfl).trans_eq (by ring)

/-- The confidence window is computed from the sample size and the model dimensions.  Paper `ext:consensus`. -/
theorem polynomial_consensus {ι : Type} [Fintype ι] {n j r k : ℕ}
    (p : Law (Pattern n r)) (d : ι → Draws j r → Pattern n r)
    (T : ι → Sides n) (L : ι → Set (Law (Pattern n r))) (t₀ : ι)
    (R : Sides n) (s u U : ℝ)
    (hp : ProbabilityLaw p) (hs : 0 < s) (hu : 0 ≤ u) (hu1 : u < 1)
    (hR : ∀ A ∈ R, internal A ∧ shortPairs p s u A)
    (hT : ∀ t, compatible (T t))
    (hQ : ∀ t v, stochastic v → quartetLaw (T t) (output (d t) v))
    (hfit : ∀ t, ∀ q ∈ L t, ∃ v, stochastic v ∧ q = output (d t) v)
    (htrue : p ∈ L t₀) (hk : 0 < k)
    (h1 : 1 ≤ U) (haU : Real.log (Fintype.card ι) ≤ U) (hd : (j : ℝ) * r ≤ U)
    (hδ : 1 ≤ U * gap s u ^ 2) (hkU : (32 * U ^ 2) ^ 2 ≤ k) :
    let N := (budget (Fintype.card ι) j r k : ℝ)
    let W := (j : ℝ) * r + Real.log (k * N)
    independentMass p (failure L T t₀ R W k) ≤ 2 / k := by
  intro N W
  have ha : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨t₀⟩
  obtain ⟨window, bound⟩ :=
    polynomial_budget (Fintype.card ι) j r k (gap s u) U ha hk h1 haU hd hδ hkU
  exact (reliable_consensus p d T L t₀ R s u W k hp hs hu hu1 hR hT hQ hfit htrue hk hk
    window).trans bound

end ContinuousLikelihood
