module

public import NetworkFit.Defs

@[expose] public section

namespace NetworkFit

theorem binomial_tangent_bound (k l : ℕ) (b s : ℝ)
    (hb0 : 0 < b) (hb1 : b < 1) (hs0 : 0 < s) (hs1 : s < 1)
    (ht : (s-b) * ((k : ℝ) - ((k : ℝ) + (l : ℝ))*b) ≤ 0) :
    s^k * (1-s)^l ≤ b^k * (1-b)^l := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos hs0 hb0)
  have h2 := Real.log_le_sub_one_of_pos
    (div_pos (sub_pos.mpr hs1) (sub_pos.mpr hb1))
  rw [Real.log_div hs0.ne' hb0.ne'] at h1
  rw [Real.log_div (sub_pos.mpr hs1).ne' (sub_pos.mpr hb1).ne'] at h2
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have ht1 := mul_le_mul_of_nonneg_left h1 hk
  have ht2 := mul_le_mul_of_nonneg_left h2 hl
  have hident : (k : ℝ) * (s / b - 1) + (l : ℝ) * ((1-s)/(1-b)-1) =
      (s-b) * ((k : ℝ) - ((k : ℝ) + (l : ℝ))*b) / (b*(1-b)) := by
    field_simp [hb0.ne', (sub_pos.mpr hb1).ne']
    ring
  have htangent : (k : ℝ) * (s / b - 1) + (l : ℝ) * ((1-s)/(1-b)-1) ≤ 0 := by
    rw [hident]
    exact div_nonpos_of_nonpos_of_nonneg ht (mul_nonneg hb0.le (sub_pos.mpr hb1).le)
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  nlinarith

theorem ray_tangent_bound (k l : ℕ) (b s : ℝ)
    (hb0 : 0 < b) (hb1 : b < 1) (hs0 : 0 < s) (hs1 : s < 1)
    (ht : (s-b) * ((k : ℝ) - ((k : ℝ) + (l : ℝ))*b) ≤ 0) :
    rayLikelihood k l s ≤ rayLikelihood k l b := by
  have h := binomial_tangent_bound k l b s hb0 hb1 hs0 hs1 ht
  have hd : (0 : ℝ) ≤ 2^l := by positivity
  have hdiv := div_le_div_of_nonneg_right h hd
  simpa [rayLikelihood, div_pow, mul_div_assoc] using hdiv

theorem rayFit_bounds (k l : ℕ) : 1/3 ≤ rayFit k l ∧ rayFit k l ≤ 1 := by
  constructor
  · exact le_max_left _ _
  · by_cases hz : k+l=0
    · have hk : k=0 := by omega
      have hl : l=0 := by omega
      norm_num [hk, hl, rayFit]
    · have hd : 0 < (k : ℝ) + (l : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hz)
      apply max_le
      · norm_num
      · exact (div_le_one hd).2 (le_add_of_nonneg_right (by positivity))

theorem rayFit_lt_one (k l : ℕ) (hl : 0 < l) : rayFit k l < 1 := by
  have hlr : (0 : ℝ) < l := by exact_mod_cast hl
  have hd : 0 < (k : ℝ) + (l : ℝ) := by positivity
  apply max_lt
  · norm_num
  · exact (div_lt_one hd).2 (by linarith)

/-- The familiar constrained binomial MLE, with both endpoint cases included. -/
theorem ray_maximum (k l : ℕ) (s : ℝ) (hs0 : 1/3 ≤ s) (hs1 : s ≤ 1) :
    rayLikelihood k l s ≤ rayEnvelope k l := by
  by_cases hl : l=0
  · subst l
    by_cases hk : k=0
    · subst k
      simp [rayLikelihood, rayEnvelope]
    · have hkr : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      have hb : rayFit k 0 = 1 := by norm_num [rayFit, hkr]
      simp only [rayEnvelope, hb, rayLikelihood, pow_zero, mul_one, one_pow]
      exact pow_le_one₀ (by linarith) hs1
  · have hlpos : 0 < l := Nat.pos_of_ne_zero hl
    have hb0 : 0 < rayFit k l := by linarith [(rayFit_bounds k l).1]
    have hb1 := rayFit_lt_one k l hlpos
    by_cases hs : s=1
    · subst s
      simp only [rayLikelihood, one_pow, sub_self, zero_div, zero_pow hl, mul_zero]
      unfold rayEnvelope rayLikelihood
      positivity
    · have hslt : s<1 := lt_of_le_of_ne hs1 hs
      apply ray_tangent_bound k l (rayFit k l) s hb0 hb1 (by linarith) hslt
      have hd : 0 < (k : ℝ) + (l : ℝ) := by positivity
      by_cases hc : (k : ℝ) / ((k : ℝ) + (l : ℝ)) ≤ 1/3
      · have hb : rayFit k l = 1/3 := max_eq_left hc
        rw [hb]
        have hn : (k : ℝ) - ((k : ℝ) + (l : ℝ))*(1/3) ≤ 0 := by
          have hh := (div_le_iff₀ hd).mp hc
          nlinarith
        exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs0) hn
      · have hb : rayFit k l = (k : ℝ) / ((k : ℝ) + (l : ℝ)) :=
          max_eq_right (le_of_not_ge hc)
        rw [hb]
        have hn : (k : ℝ) - ((k : ℝ) + (l : ℝ)) *
            ((k : ℝ) / ((k : ℝ) + (l : ℝ))) = 0 := by field_simp; ring
        rw [hn, mul_zero]

theorem rayEnvelope_positive (k l : ℕ) : 0 < rayEnvelope k l := by
  by_cases hl : l=0
  · subst l
    unfold rayEnvelope rayLikelihood
    have hb : 0 < rayFit k 0 := by linarith [(rayFit_bounds k 0).1]
    simpa using pow_pos hb k
  · have hb : 0 < rayFit k l := by linarith [(rayFit_bounds k l).1]
    have hc : 0 < 1-rayFit k l := sub_pos.mpr (rayFit_lt_one k l (Nat.pos_of_ne_zero hl))
    unfold rayEnvelope rayLikelihood
    positivity

theorem treeEnvelope_positive (c : Counts) : 0 < treeEnvelope c := by
  exact lt_of_lt_of_le (rayEnvelope_positive _ _) (le_max_left _ _)

theorem tree_ray_envelope (c : Counts) (j : Fin 3) (s : ℝ)
    (hs0 : 1/3 ≤ s) (hs1 : s ≤ 1) :
    quartetLikelihood c (treeRay j s) ≤ treeEnvelope c := by
  rcases c with ⟨a, b, c⟩
  fin_cases j <;> norm_num
  · have h := ray_maximum a (b+c) s hs0 hs1
    have hi : quartetLikelihood (a,b,c) (treeRay 0 s) = rayLikelihood a (b+c) s := by
      simp [quartetLikelihood, treeRay, rayLikelihood, pow_add]
      ring
    rw [hi]
    exact h.trans (le_max_left _ _)
  · have h := ray_maximum b (a+c) s hs0 hs1
    have hi : quartetLikelihood (a,b,c) (treeRay 1 s) = rayLikelihood b (a+c) s := by
      simp [quartetLikelihood, treeRay, rayLikelihood, pow_add]
      ring
    rw [hi]
    exact h.trans ((le_max_left _ _).trans (le_max_right _ _))
  · have h := ray_maximum c (a+b) s hs0 hs1
    have hi : quartetLikelihood (a,b,c) (treeRay 2 s) = rayLikelihood c (a+b) s := by
      simp [quartetLikelihood, treeRay, rayLikelihood, pow_add]
      ring
    rw [hi]
    exact h.trans ((le_max_right _ _).trans (le_max_right _ _))

end NetworkFit
