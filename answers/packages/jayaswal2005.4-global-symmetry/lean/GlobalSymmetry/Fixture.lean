import GlobalSymmetry.Defs

noncomputable section

open scoped Classical

namespace GlobalSymmetry
open scoped BigOperators
set_option maxHeartbeats 2300000
set_option maxRecDepth 100000

/-- Independent finite certificate over the actual 24 by 24 permutation
space. These are coefficients of the displayed matrices, not supplied costs. -/
theorem fixture_coefficients :
    (coef0 identity4 identity4 = 0 ∧ coef1 identity4 = 0 ∧ coef2 identity4 = 24) ∧
    (coef0 trap4 trap4 = 64 ∧ coef1 trap4 = 0 ∧ coef2 trap4 = 16) ∧
    (∀ s u : Perm4, s ≠ identity4 ∨ u ≠ identity4 →
      40 ≤ coef0 s u - |coef1 s| - |coef2 s - 24|) ∧
    (∀ s : Perm4, s ≠ trap4 →
      384 ≤ (coef0 s trap4 - 64) - |coef1 s| - |coef2 s - 16|) ∧
    (∀ u : Perm4, u ≠ trap4 →
      384 ≤ (coef0 trap4 u - 64) - |coef1 trap4| - |coef2 trap4 - 16|) := by
  simp only [coef0, coef1, coef2, pairCost, asymmetry, Fin.sum_univ_succ, Fin.sum_univ_zero]
  decide +kernel

/-- Exact finite coefficient expansion valid for every rational perturbation. -/
theorem fixture_polynomial (t : ℚ) (s u : Perm4) :
    fixtureScore t s u = coef0 s u + coef1 s * t + coef2 s * t^2 := by
  simp only [fixtureScore, coef0, coef1, coef2, pairCost, asymmetry,
    relabel, identity4, Equiv.refl_apply, Fin.sum_univ_succ]
  ring

lemma quadratic_lower (a b c t : ℚ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    a - |b| - |c| ≤ a + b*t + c*t^2 := by
  have hts : 0 ≤ t^2 := sq_nonneg t
  have hts1 : t^2 ≤ 1 := by nlinarith
  have hbabs : |b*t| ≤ |b| := by
    rw [abs_mul, abs_of_nonneg h0]
    exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg b)).trans_eq (mul_one _)
  have hcabs : |c*t^2| ≤ |c| := by
    rw [abs_mul, abs_of_nonneg hts]
    exact (mul_le_mul_of_nonneg_left hts1 (abs_nonneg c)).trans_eq (mul_one _)
  have hb := neg_abs_le (b*t)
  have hc := neg_abs_le (c*t^2)
  linarith

/-- Uniform positive global and coordinate-descent gaps on [0,1]. -/
theorem fixture_global_and_local (t : ℚ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    fixtureScore t identity4 identity4 = 24*t^2 ∧
    fixtureScore t trap4 trap4 = 64 + 16*t^2 ∧
    (∀ s u : Perm4, s ≠ identity4 ∨ u ≠ identity4 →
      24*t^2 + 40 ≤ fixtureScore t s u) ∧
    (∀ s : Perm4, s ≠ trap4 →
      fixtureScore t trap4 trap4 + 384 ≤ fixtureScore t s trap4) ∧
    (∀ u : Perm4, u ≠ trap4 →
      fixtureScore t trap4 trap4 + 384 ≤ fixtureScore t trap4 u) := by
  obtain ⟨hid, htrap, hglobal, hleft, hright⟩ := fixture_coefficients
  have hi : fixtureScore t identity4 identity4 = 24*t^2 := by
    rw [fixture_polynomial, hid.1, hid.2.1, hid.2.2]
    ring
  have ht : fixtureScore t trap4 trap4 = 64 + 16*t^2 := by
    rw [fixture_polynomial, htrap.1, htrap.2.1, htrap.2.2]
    ring
  refine ⟨hi, ht, ?_, ?_, ?_⟩
  · intro s u hne
    have hf := hglobal s u hne
    have hl := quadratic_lower (coef0 s u) (coef1 s) (coef2 s - 24) t h0 h1
    rw [fixture_polynomial]
    nlinarith
  · intro s hne
    have hf := hleft s hne
    have hl := quadratic_lower (coef0 s trap4 - 64) (coef1 s) (coef2 s - 16) t h0 h1
    rw [ht, fixture_polynomial]
    nlinarith
  · intro u hne
    have hf := hright u hne
    have hl := quadratic_lower (coef0 trap4 u - 64) (coef1 trap4) (coef2 trap4 - 16) t h0 h1
    rw [ht, fixture_polynomial]
    nlinarith

/-- The matrices are actual positive normalized edge joint distributions
with matching uniform endpoint marginals for every 0 < t < 1. -/
theorem fixture_probability_matrices (t : ℚ) (h0 : 0 < t) (h1 : t < 1) :
    (∀ i j, 0 < (fixtureA i j + t * fixtureH i j) / 400) ∧
    (∀ i, (∑ j, (fixtureA i j + t * fixtureH i j) / 400) = 1/4) ∧
    (∀ j, (∑ i, (fixtureA i j + t * fixtureH i j) / 400) = 1/4) ∧
    (∀ i j, 0 < fixtureA i j / 400) ∧
    (∀ i, (∑ j, fixtureA i j / 400) = 1/4) ∧
    (∀ j, (∑ i, fixtureA i j / 400) = 1/4) ∧
    (∀ i j, 0 < fixtureB i j / 400) ∧
    (∀ i, (∑ j, fixtureB i j / 400) = 1/4) ∧
    (∀ j, (∑ i, fixtureB i j / 400) = 1/4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [fixtureA, fixtureH] <;> linarith
  · intro i
    fin_cases i <;> simp [fixtureA, fixtureH, Fin.sum_univ_succ] <;> ring
  · intro j
    fin_cases j <;> simp [fixtureA, fixtureH, Fin.sum_univ_succ] <;> ring
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [fixtureA]
  · intro i
    fin_cases i <;> norm_num [fixtureA, Fin.sum_univ_succ]
  · intro j
    fin_cases j <;> norm_num [fixtureA, Fin.sum_univ_succ]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [fixtureB]
  · intro i
    fin_cases i <;> norm_num [fixtureB, Fin.sum_univ_succ]
  · intro j
    fin_cases j <;> norm_num [fixtureB, Fin.sum_univ_succ]

/-- Unbounded approximation ratio with strictly positive optimal values. -/
theorem unbounded_local_ratio (K : ℚ) (hK : 0 < K) :
    ∃ t : ℚ, 0 < t ∧ t < 1 ∧
      0 < fixtureScore t identity4 identity4 ∧
      K * fixtureScore t identity4 identity4 < fixtureScore t trap4 trap4 := by
  let t : ℚ := 1 / (K + 2)
  have hden : 0 < K + 2 := by linarith
  have ht0 : 0 < t := one_div_pos.mpr hden
  have ht1 : t < 1 := by
    dsimp [t]
    apply (div_lt_one hden).mpr
    linarith
  obtain ⟨hi, htrap, _, _, _⟩ := fixture_global_and_local t ht0.le ht1.le
  refine ⟨t, ht0, ht1, ?_, ?_⟩
  · rw [hi]
    positivity
  · rw [hi, htrap]
    have hbig : 24*K < 64*(K+2)^2 + 16 := by nlinarith [sq_nonneg K]
    have hsq : 0 < (K+2)^2 := sq_pos_of_pos hden
    have hdiv := (div_lt_div_iff_of_pos_right hsq).mpr hbig
    convert hdiv using 1 <;> dsimp [t] <;> field_simp [ne_of_gt hden] <;> ring

end GlobalSymmetry
