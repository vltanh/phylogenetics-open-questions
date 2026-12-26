import TauCone.Expectation

set_option autoImplicit false

open MeasureTheory

namespace TauCone

theorem uniform_square_mean : (∫ x in (0:ℝ)..1, x^2) = 1/3 := by
  norm_num [intervalIntegral.integral_pow]

theorem uniform_square_variance :
    (∫ x in (0:ℝ)..1, (x^2-1/3)^2) = 4/45 := by
  have h4 : IntervalIntegrable (fun x : ℝ => x^4) volume 0 1 :=
    (continuous_id.pow 4).intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun x : ℝ => (2/3)*x^2) volume 0 1 :=
    (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 1
  have h0 : IntervalIntegrable (fun _ : ℝ => (1/9:ℝ)) volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have heq : (fun x : ℝ => (x^2-1/3)^2) =
      (fun x : ℝ => x^4-(2/3)*x^2+1/9) := by funext x; ring
  rw [heq, intervalIntegral.integral_add (h4.sub h2) h0,
    intervalIntegral.integral_sub h4 h2, intervalIntegral.integral_const_mul]
  norm_num [intervalIntegral.integral_pow]

/-- The finite variance identity used for squared uniform coordinates.
Centered cross moments vanish under pairwise independence. -/
theorem centered_linear_variance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (I : Finset ℕ) (X : ℕ → Ω → ℝ) (c v : ℕ → ℝ)
    (hij : ∀ i ∈ I, ∀ j ∈ I, Integrable (fun ω => X i ω * X j ω) μ)
    (hcross : ∀ i ∈ I, ∀ j ∈ I,
      (∫ ω, X i ω * X j ω ∂μ) = if i=j then v i else 0) :
    (∫ ω, (∑ i ∈ I, c i * X i ω)^2 ∂μ) = ∑ i ∈ I, (c i)^2 * v i := by
  classical
  have hexp (ω : Ω) : (∑ i ∈ I, c i * X i ω)^2 =
      ∑ i ∈ I, ∑ j ∈ I, (c i*c j)*(X i ω*X j ω) := by
    rw [pow_two, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hterm (i : ℕ) (hi : i ∈ I) (j : ℕ) (hj : j ∈ I) :
      Integrable (fun ω => (c i*c j)*(X i ω*X j ω)) μ :=
    (hij i hi j hj).const_mul (c i*c j)
  calc
    _ = ∫ ω, ∑ i ∈ I, ∑ j ∈ I, (c i*c j)*(X i ω*X j ω) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall hexp)
    _ = ∑ i ∈ I, ∑ j ∈ I, (c i*c j)*(if i=j then v i else 0) := by
      rw [integral_finsetSum I (fun i hi => integrable_finsetSum I (hterm i hi))]
      apply Finset.sum_congr rfl
      intro i hi
      rw [integral_finsetSum I (hterm i hi)]
      apply Finset.sum_congr rfl
      intro j hj
      rw [integral_const_mul, hcross i hi j hj]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [hi, mul_ite, pow_two]

theorem normalized_mass (n : ℕ) (u : ℕ → ℝ) (I : Finset ℕ) :
    mass (normalizedMasses n u) I = mass u I / mass u (axes n) := by
  simp only [mass, normalizedMasses, Finset.sum_div]

theorem normalized_raw {n : ℕ} {u : ℕ → ℝ}
    (hu : ∀ i, 0 ≤ u i) (ht : 0 < mass u (axes n)) :
    Normalized n (normalizedMasses n u) := by
  refine ⟨fun i => div_nonneg (hu i) ht.le, ?_⟩
  rw [normalized_mass, div_self (ne_of_gt ht)]

theorem normalized_half_of_signed_nonneg {n k : ℕ} {u : ℕ → ℝ}
    (ht : 0 < mass u (axes n)) (hd : 0 ≤ signedMass n k u) :
    mass (normalizedMasses n u) (peripheral n k) ≤ 1/2 := by
  rw [normalized_mass]
  apply (div_le_iff₀ ht).mpr
  unfold signedMass at hd
  linarith

/-- Elementary pointwise Chebyshev step; no probability axiom is used. -/
theorem square_one_of_negative {x a : ℝ} (ha : 0 < a) (hx : x < 0) :
    1 ≤ (x-a)^2/a^2 := by
  apply (one_le_div (sq_pos_of_pos ha)).mpr
  have hax : x*a < 0 := mul_neg_of_neg_of_pos hx ha
  nlinarith [sq_nonneg x]

theorem cube_failure_domination {α : Type*} {n k : ℕ}
    {A B : ℕ → Setoid α} {u v : ℕ → ℝ} {a : ℝ}
    (hk : 2 ≤ k) (hkn : 2*k ≤ n)
    (hA : ChainMonotone A) (hB : ChainMonotone B)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hut : 0 < mass u (axes n)) (hvt : 0 < mass v (axes n)) (ha : 0 < a) :
    failure n A B (normalizedMasses n u) (normalizedMasses n v) ≤
      badCount n k A B +
      ((signedMass n k u-a)^2/a^2 + (signedMass n k v-a)^2/a^2) := by
  classical
  have hp := normalized_raw hu hut
  have hq := normalized_raw hv hvt
  have hs₁ : 0 ≤ (signedMass n k u-a)^2/a^2 :=
    div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hs₂ : 0 ≤ (signedMass n k v-a)^2/a^2 :=
    div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hb : 0 ≤ badCount n k A B := by
    exact add_nonneg (add_nonneg (add_nonneg (flag_nonneg _) (flag_nonneg _))
      (flag_nonneg _)) (flag_nonneg _)
  by_cases hc : ConeTest n A B (normalizedMasses n u) (normalizedMasses n v)
  · simp only [failure, flag, hc, not_true_eq_false, if_false]
    linarith
  · have hf : failure n A B (normalizedMasses n u) (normalizedMasses n v) = 1 := by
      simp [failure, flag, hc]
    rw [hf]
    by_cases hg : Good n k A B
    · by_cases hd₁ : 0 ≤ signedMass n k u
      · by_cases hd₂ : 0 ≤ signedMass n k v
        · have hhalf₁ := normalized_half_of_signed_nonneg hut hd₁
          have hhalf₂ := normalized_half_of_signed_nonneg hvt hd₂
          exact False.elim (hc (peripheral_certificate hk hkn hA hB hg hp hq
            (by linarith)))
        · have hh := square_one_of_negative ha (lt_of_not_ge hd₂)
          linarith
      · have hh := square_one_of_negative ha (lt_of_not_ge hd₁)
        linarith
    · have hh := one_le_bad_of_not_good hg
      linarith

/-- The original uniform-cube moment values enter explicitly. The paper derives
them from independent squared uniform coordinates; this theorem integrates the
actual canonical failure and raw-length certificate. -/
theorem expected_cube_failure {Ω α : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n k : ℕ} (A B : Ω → ℕ → Setoid α) (u v : Ω → ℕ → ℝ)
    (hk : 2 ≤ k) (hkn : 2*k ≤ n) (hd : 0 < (n:ℝ)+4-4*(k:ℝ))
    (hA : ∀ ω, ChainMonotone (A ω)) (hB : ∀ ω, ChainMonotone (B ω))
    (hu : ∀ ω i, 0 ≤ u ω i) (hv : ∀ ω i, 0 ≤ v ω i)
    (hut : ∀ ω, 0 < mass (u ω) (axes n)) (hvt : ∀ ω, 0 < mass (v ω) (axes n))
    (hfi : Integrable (fun ω => failure n (A ω) (B ω)
      (normalizedMasses n (u ω)) (normalizedMasses n (v ω))) μ)
    (hbi : Integrable (fun ω => badCount n k (A ω) (B ω)) μ)
    (hsi₁ : Integrable (fun ω => (signedMass n k (u ω)-cubeMean n k)^2) μ)
    (hsi₂ : Integrable (fun ω => (signedMass n k (v ω)-cubeMean n k)^2) μ)
    (hb : (∫ ω, badCount n k (A ω) (B ω) ∂μ) ≤
      2*cherryBound n k + 2*cutBound n k)
    (hm₁ : (∫ ω, (signedMass n k (u ω)-cubeMean n k)^2 ∂μ) = cubeVariance n)
    (hm₂ : (∫ ω, (signedMass n k (v ω)-cubeMean n k)^2 ∂μ) = cubeVariance n) :
    (∫ ω, failure n (A ω) (B ω)
      (normalizedMasses n (u ω)) (normalizedMasses n (v ω)) ∂μ) ≤ cubeBound n k := by
  have ha : 0 < cubeMean n k := by unfold cubeMean; positivity
  have hi₁ := hsi₁.div_const ((cubeMean n k)^2)
  have hi₂ := hsi₂.div_const ((cubeMean n k)^2)
  have h := integrate_certificate μ hfi hbi (hi₁.add hi₂)
    (fun ω => cube_failure_domination hk hkn (hA ω) (hB ω)
      (hu ω) (hv ω) (hut ω) (hvt ω) ha)
  rw [integral_add hi₁ hi₂, integral_div, integral_div, hm₁, hm₂] at h
  have h' := h.trans (add_le_add_right hb _)
  calc
    _ ≤ 2*cherryBound n k + 2*cutBound n k +
      (cubeVariance n/(cubeMean n k)^2 + cubeVariance n/(cubeMean n k)^2) := h'
    _ = cubeBound n k := by
      unfold cubeBound cubeVariance cubeMean
      field_simp [ne_of_gt hd]
      <;> ring

theorem cube_choice_valid {n : ℕ} (hn : 6 ≤ n) :
    2 ≤ n/6+1 ∧ 2*(n/6+1) ≤ n := by omega

theorem cube_bound_linear_rate {n : ℕ} (hn : 6 ≤ n) :
    cubeBound n (n/6+1) ≤ 272/(5*((n:ℝ)-1)) := by
  let k : ℕ := n/6+1
  have hnR : (6:ℝ) ≤ n := by exact_mod_cast hn
  have hk : 2 ≤ k := (cube_choice_valid hn).1
  have hkR : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hkn : (n:ℝ) ≤ 6*(k:ℝ) := by
    exact_mod_cast (show n ≤ 6*k by dsimp [k]; omega)
  have hnk : 6*(k:ℝ) ≤ (n:ℝ)+6 := by
    exact_mod_cast (show 6*k ≤ n+6 by dsimp [k]; omega)
  have hN : 0 < (n:ℝ)-1 := by linarith
  have hK1 : 0 < (k:ℝ)+1 := by positivity
  have hK2 : 0 < (k:ℝ)+2 := by positivity
  have hD : 0 < (n:ℝ)+4-4*(k:ℝ) := by linarith
  have hD3 : (n:ℝ) ≤ 3*((n:ℝ)+4-4*(k:ℝ)) := by linarith
  have ha : 2*cherryBound n k ≤ 20/((n:ℝ)-1) := by
    have hr : ((n:ℝ)-(k:ℝ))/((k:ℝ)+1) ≤ 5 :=
      (div_le_iff₀ hK1).mpr (by linarith)
    calc
      _ = (4/((n:ℝ)-1))*(((n:ℝ)-(k:ℝ))/((k:ℝ)+1)) := by
        unfold cherryBound
        field_simp [ne_of_gt hN, ne_of_gt hK1] <;> ring
      _ ≤ (4/((n:ℝ)-1))*5 :=
        mul_le_mul_of_nonneg_left hr (by positivity)
      _ = _ := by ring
  have hb : 2*cutBound n k ≤ 20/((n:ℝ)-1) := by
    have hr : ((n:ℝ)-(k:ℝ)-1)/((k:ℝ)+2) ≤ 5 :=
      (div_le_iff₀ hK2).mpr (by linarith)
    calc
      _ = (4/((n:ℝ)-1))*(((n:ℝ)-(k:ℝ)-1)/((k:ℝ)+2)) := by
        unfold cutBound
        field_simp [ne_of_gt hN, ne_of_gt hK2] <;> ring
      _ ≤ (4/((n:ℝ)-1))*5 :=
        mul_le_mul_of_nonneg_left hr (by positivity)
      _ = _ := by ring
  have hc : 8*((n:ℝ)-2)/(5*((n:ℝ)+4-4*(k:ℝ))^2) ≤ 72/(5*(n:ℝ)) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hprod := mul_nonneg
      (show 0 ≤ 3*((n:ℝ)+4-4*(k:ℝ))-(n:ℝ) by linarith)
      (show 0 ≤ 3*((n:ℝ)+4-4*(k:ℝ))+(n:ℝ) by linarith)
    nlinarith
  have hc' : 72/(5*(n:ℝ)) ≤ 72/(5*((n:ℝ)-1)) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  change cubeBound n k ≤ _
  unfold cubeBound
  calc
    _ ≤ 20/((n:ℝ)-1) + 20/((n:ℝ)-1) + 72/(5*((n:ℝ)-1)) :=
      add_le_add (add_le_add ha hb) (hc.trans hc')
    _ = _ := by field_simp [ne_of_gt hN] <;> ring

theorem cube_probability_linear_rate {μ : ℕ → ℝ}
    (hfinite : ∀ n k, 2 ≤ k → 2*k ≤ n → 0 < (n:ℝ)+4-4*(k:ℝ) →
      1-μ n ≤ cubeBound n k) {n : ℕ} (hn : 6 ≤ n) :
    1-μ n ≤ 272/(5*((n:ℝ)-1)) := by
  have hvalid := cube_choice_valid hn
  have hd : 0 < (n:ℝ)+4-4*((n/6+1:ℕ):ℝ) := by
    have hnR : (6:ℝ) ≤ n := by exact_mod_cast hn
    have hkR : 6*((n/6+1:ℕ):ℝ) ≤ (n:ℝ)+6 := by
      exact_mod_cast (show 6*(n/6+1) ≤ n+6 by omega)
    linarith
  exact (hfinite n (n/6+1) hvalid.1 hvalid.2 hd).trans (cube_bound_linear_rate hn)

end TauCone
