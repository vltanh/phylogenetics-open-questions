import RandomTreeDistance.Defs

namespace RandomTreeDistance

open Filter

/-- The strict majority threshold and the real-log domain coincide. -/
theorem distance_defined_iff {sites : ℕ} (x : Pattern sites) (hs : 0 < sites) :
    empiricalDistance x ≠ none ↔ sites < 2 * agreeCount x := by
  have hsReal : (0 : ℝ) < (sites : ℝ) := by exact_mod_cast hs
  have hcorr : 0 < empiricalCorrelation x ↔ sites < 2 * agreeCount x := by
    unfold empiricalCorrelation
    rw [sub_pos, lt_div_iff₀ hsReal, one_mul]
    constructor <;> intro h <;> exact_mod_cast h
  by_cases hc : 0 < empiricalCorrelation x
  · simp [empiricalDistance, hs, hc, hcorr.mp hc]
  · have hnot : ¬ sites < 2 * agreeCount x := fun h => hc (hcorr.mpr h)
    simp [empiricalDistance, hs, hc, hnot]

/-- Fair first and second moments of the product likelihood. -/
theorem likelihood_moments (sites : ℕ) (r : ℝ) :
    fairExpectation sites (likelihood r) = 1 ∧
    fairExpectation sites (fun x => likelihood r x ^ 2) = (1 + r ^ 2) ^ sites := by
  -- Separate one independent Boolean factor at a time in the finite sum.
  sorry

/-- Theorem 1, finite independent-site bound for a single pair. -/
theorem pair_probability_upper (sites : ℕ) (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    positiveProbability sites r ≤ upper sites r := by
  -- Pair fair sign profiles by negation. Apply the mean-zero identity to the
  -- positive part of likelihood minus one, followed by Cauchy–Schwarz.
  have moments := likelihood_moments sites r
  sorry

/-- Theorem 1, conditional on the choice of tree and edge rates. -/
theorem conditional_upper (exp : Experiment) (f : ℕ → ℝ) (n sites : ℕ)
    (t : Fin (exp.modelCount n)) (hs : 0 < sites) (hf₀ : 0 < f n) (hf₁ : f n < 1 / 2)
    (hcor : exp.correlationBound f) :
    exp.success n t sites ≤ min 1 (upper sites ((1 - 2 * f n) ^ exp.diameter n t)) := by
  have hbase₀ : 0 ≤ 1 - 2 * f n := by linarith
  have hbase₁ : 1 - 2 * f n ≤ 1 := by linarith
  have hpow := pow_le_pow_left₀ hbase₀ hbase₁ (exp.diameter n t)
  rw [one_pow] at hpow
  obtain ⟨hcor₀, hcor₁⟩ := hcor n t hf₀ hf₁
  refine le_min (exp.success_bounds n t sites).2 ?_
  calc
    exp.success n t sites ≤ positiveProbability sites (exp.correlation n t) :=
      exp.finite_required n t sites hs
    _ ≤ upper sites (exp.correlation n t) :=
      pair_probability_upper sites _ hcor₀ (hcor₁.trans hpow)
    _ ≤ upper sites ((1 - 2 * f n) ^ exp.diameter n t) := by
      have hsq := pow_le_pow_left₀ hcor₀ hcor₁ 2
      have hadd := add_le_add_left hsq 1
      have hpow' := pow_le_pow_left₀ (by positivity) hadd sites
      have hsqrt := Real.sqrt_le_sqrt (sub_le_sub_right hpow' 1)
      unfold upper
      linarith

/-- Corollary 2, the probability bound integrated over topology. -/
theorem joint_probability_upper (exp : Experiment) (f : ℕ → ℝ) (n sites : ℕ)
    (hs : 0 < sites) (hf₀ : 0 < f n) (hf₁ : f n < 1 / 2) (hcor : exp.correlationBound f)
    (d η : ℝ) (hd : 0 ≤ d) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1)
    (short : exp.shortMass n d ≤ η) :
    exp.jointSuccess n sites ≤ (1 + η) / 2 +
      (1 / 2) * Real.sqrt ((1 + Real.exp (-2 * rateExponent (f n) * d)) ^ sites - 1) := by
  -- Split the finite sum at diameter d and use the conditional bound on the long part.
  sorry

/-- Corollary 2, the necessary number of sites. -/
theorem joint_sample_lower (exp : Experiment) (f : ℕ → ℝ) (n sites : ℕ)
    (hs : 0 < sites) (hf₀ : 0 < f n) (hf₁ : f n < 1 / 2) (hcor : exp.correlationBound f)
    (d η ε : ℝ) (hd : 0 ≤ d) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1)
    (short : exp.shortMass n d ≤ η) (hgap : η < 1 - 2 * ε)
    (hconfidence : 1 - ε ≤ exp.jointSuccess n sites) :
    Real.exp (2 * rateExponent (f n) * d) * Real.log (1 + (1 - 2 * ε - η) ^ 2) ≤ (sites : ℝ) := by
  -- Rearrange the probability bound, square the nonnegative gap, then use log (1 + x) ≤ x.
  have bound := joint_probability_upper exp f n sites hs hf₀ hf₁ hcor d η hd hη₀ hη₁ short
  sorry

/-- Corollary 3, fixed confidence under the uniform diameter facts. -/
theorem uniform_fixed_confidence (exp : Experiment) (f g ε : ℝ) (hf₀ : 0 < f)
    (hfg : f ≤ g) (hg₁ : g < 1 / 2) (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (hcor : exp.correlationBound (fun _ => f))
    (hsufficient : exp.sufficientBound (fun _ => f) (fun _ => g))
    (hdiam : exp.uniformDiameterFacts) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n in atTop, ∀ sites : ℕ, 0 < sites →
      (1 - ε ≤ exp.jointSuccess n sites → Real.exp (c * Real.sqrt n) ≤ (sites : ℝ)) ∧
      (Real.exp (C * Real.sqrt n) ≤ (sites : ℝ) → 1 - ε ≤ exp.jointSuccess n sites) := by
  -- Use the lower and upper fixed diameter quantiles in the joint bounds.
  sorry

/-- Corollary 3, joint consistency under the uniform diameter facts. -/
theorem uniform_consistency_iff (exp : Experiment) (f g : ℝ) (hf₀ : 0 < f)
    (hfg : f ≤ g) (hg₁ : g < 1 / 2) (samples : ℕ → ℕ) (hsites : ∀ n, 0 < samples n)
    (hcor : exp.correlationBound (fun _ => f))
    (hsufficient : exp.sufficientBound (fun _ => f) (fun _ => g))
    (hdiam : exp.uniformDiameterFacts) :
    Tendsto (fun n : ℕ => exp.jointSuccess n (samples n)) atTop (nhds 1) ↔
      Tendsto (fun n : ℕ => Real.log (samples n) / Real.sqrt n) atTop atTop := by
  -- The upper quantiles give sufficiency. If the logarithmic ratio is bounded
  -- on a subsequence, a fixed positive mass has diameter above its saturation scale.
  sorry

/-- Corollary 3, small and large powers under the Yule diameter facts. -/
theorem yule_polynomial_bounds (exp : Experiment) (f g : ℝ) (hf₀ : 0 < f)
    (hfg : f ≤ g) (hg₁ : g < 1 / 2)
    (hcor : exp.correlationBound (fun _ => f))
    (hsufficient : exp.sufficientBound (fun _ => f) (fun _ => g))
    (hdiam : exp.yuleDiameterFacts) :
    ∃ a A : ℝ, 0 < a ∧ 0 < A ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ sites : ℕ, 0 < sites →
        (sites : ℝ) ≤ Real.exp (a * Real.log n) → exp.jointSuccess n sites ≤ 1 / 2 + ε) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ sites : ℕ, 0 < sites →
        Real.exp (A * Real.log n) ≤ (sites : ℝ) → 1 - ε ≤ exp.jointSuccess n sites) := by
  -- Substitute the lower and upper logarithmic diameter bounds.
  sorry

/-- The variable mutation interval in Part II, Table 1, and the bounds in §3. -/
theorem variable_rate_bounds (uniform yule : Experiment) (ε : ℝ)
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (hcor : uniform.correlationBound (fun n => 1 / Real.log n))
    (huniformUpper : uniform.sufficientBound (fun n => 1 / Real.log n)
      (fun n => Real.log (Real.log n) / Real.log n))
    (hyuleUpper : yule.sufficientBound (fun n => 1 / Real.log n)
      (fun n => Real.log (Real.log n) / Real.log n))
    (huniform : uniform.uniformDiameterFacts) (hyule : yule.yuleDiameterFacts) :
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n in atTop, ∀ sites : ℕ, 0 < sites →
      (1 - ε ≤ uniform.jointSuccess n sites →
        Real.exp (c * Real.sqrt n / Real.log n) ≤ (sites : ℝ)) ∧
      (Real.exp (C * Real.sqrt n * Real.log (Real.log n) / Real.log n) ≤ (sites : ℝ) →
        1 - ε ≤ uniform.jointSuccess n sites)) ∧
    (∃ A : ℝ, 0 < A ∧ ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ sites : ℕ, 0 < sites →
      Real.exp (A * Real.log (Real.log n)) ≤ (sites : ℝ) → 1 - η ≤ yule.jointSuccess n sites) := by
  -- Apply the finite bounds with n-dependent edge rates and expand the logarithms.
  sorry

end RandomTreeDistance
