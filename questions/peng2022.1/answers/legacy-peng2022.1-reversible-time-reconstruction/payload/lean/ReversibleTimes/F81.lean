import ReversibleTimes.Moments

noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace ReversibleTimes

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem pair_observation_exact (π f : κ → ℝ) (hf : mean π f = 0)
    {λ θ : ℝ} (hλ : 0 ≤ λ) (hθ : 0 < θ) (t : ℝ) :
    pairObservation π f λ θ t =
      mean π (fun i => (f i)^2) * pairMode λ θ t := by
  have hg : ∀ x : ℝ, mean π (fun r => (transport π λ (t + x) f r)^2) =
      (Real.exp (-2 * λ * t) * mean π (fun i => (f i)^2)) *
        Real.exp (-(2 * λ) * x) := by
    intro x
    simp_rw [transport_centered π f hf, mul_pow]
    rw [mean_const_mul, pow_two, ← Real.exp_add,
      show -λ * (t + x) + -λ * (t + x) = -2 * λ * t + -(2 * λ) * x by ring,
      Real.exp_add]
    ring
  unfold pairObservation
  simp_rw [hg]
  have he : (fun x : ℝ =>
      coalescentRate θ * Real.exp (-coalescentRate θ * x) *
        ((Real.exp (-2 * λ * t) * mean π (fun i => (f i)^2)) *
          Real.exp (-(2 * λ) * x))) =
      (fun x => (Real.exp (-2 * λ * t) * mean π (fun i => (f i)^2)) *
        (coalescentRate θ * Real.exp (-coalescentRate θ * x) *
          Real.exp (-(2 * λ) * x))) := by funext x; ring
  rw [he, integral_const_mul]
  calc
    _ = mean π (fun i => (f i)^2) * pairHistory λ θ t := by
      dsimp [pairHistory, tailTransform]
      ring
    _ = _ := by rw [pair_history_exact hλ hθ]

theorem normalized_pair_observation (π f : κ → ℝ) (hf : mean π f = 0)
    (hm : mean π (fun i => (f i)^2) ≠ 0)
    {λ θ : ℝ} (hλ : 0 ≤ λ) (hθ : 0 < θ) (t : ℝ) :
    pairObservation π f λ θ t / mean π (fun i => (f i)^2) = pairMode λ θ t := by
  rw [pair_observation_exact π f hf hλ hθ]
  field_simp [hm]

theorem normalized_triple_observation (π f : κ → ℝ) (hf : mean π f = 0)
    (hm : mean π (fun i => (f i)^3) ≠ 0)
    {λ θ : ℝ} (hλ : 0 ≤ λ) (hθ : 0 < θ) (t₁ t₂ : ℝ) :
    tripleObservation π f λ θ t₁ t₂ / mean π (fun i => (f i)^3) =
      tripleMode λ θ t₁ t₂ := by
  rw [triple_observation_exact π f hf hλ hθ]
  field_simp [hm]

theorem triple_mode_pos {λ θ : ℝ} (hλ : 0 ≤ λ) (hθ : 0 < θ) (t₁ t₂ : ℝ) :
    0 < tripleMode λ θ t₁ t₂ := by
  exact div_pos (Real.exp_pos _) (by dsimp; positivity)

theorem f81_observable_ratio {λ θ : ℝ} (hλ : 0 ≤ λ) (hθ : 0 < θ) (t₁ t₂ : ℝ) :
    tripleRatio (pairMode λ θ t₁) (pairMode λ θ t₂) (tripleMode λ θ t₁ t₂) =
      f81Ratio (θ * λ) := by
  have hd : 1 + θ * λ ≠ 0 := by positivity
  have hh : 1 + θ * λ / 2 ≠ 0 := by positivity
  have he : Real.exp (-2 * λ * t₁) * (Real.exp (-2 * λ * t₂))^2 =
      (Real.exp (-λ * (t₁ + 2 * t₂)))^2 := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add, pow_two, ← Real.exp_add]
    congr 1
    ring
  have hfactor (u v w d h : ℝ) (hw : w ≠ 0) (hd : d ≠ 0) (hh : h ≠ 0) :
      ((u / d) * (v / d)^2) / (w / (h * d))^2 =
        (u * v^2 / w^2) * (h^2 / d) := by
    field_simp [hw, hd, hh]
    ring
  unfold tripleRatio pairMode tripleMode f81Ratio
  rw [hfactor _ _ _ _ _ (Real.exp_ne_zero _) hd hh, he,
    div_self (pow_ne_zero 2 (Real.exp_ne_zero _)), one_mul]
  field_simp [hd]
  ring

theorem f81_ratio_excess {z : ℝ} (hz : 0 ≤ z) :
    f81Ratio z - 1 = z^2 / (4 * (1 + z)) := by
  unfold f81Ratio
  field_simp [ne_of_gt (show 0 < 1 + z by linarith)]
  ring

theorem f81_ratio_gt_one {z : ℝ} (hz : 0 < z) : 1 < f81Ratio z := by
  have he := f81_ratio_excess hz.le
  have hp : 0 < z^2 / (4 * (1 + z)) := by positivity
  linarith

/-- The nonnegative branch of the square root gives a closed population-size inverse. -/
theorem f81_population_inverse {z : ℝ} (hz : 0 ≤ z) :
    recoverScaledPopulation (f81Ratio z) = z := by
  let δ := z * (z + 2) / (4 * (1 + z))
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hs : (f81Ratio z) * (f81Ratio z - 1) = δ^2 := by
    rw [f81_ratio_excess hz]
    dsimp [f81Ratio, δ]
    field_simp [ne_of_gt (show 0 < 1 + z by linarith)]
    ring
  rw [recoverScaledPopulation, hs, Real.sqrt_sq hδ]
  dsimp [f81Ratio, δ]
  field_simp [ne_of_gt (show 0 < 1 + z by linarith)]
  ring

theorem f81_recover_population {λ θ : ℝ} (hλ : 0 < λ) (hθ : 0 < θ) (t₁ t₂ : ℝ) :
    recoverScaledPopulation
      (tripleRatio (pairMode λ θ t₁) (pairMode λ θ t₂) (tripleMode λ θ t₁ t₂)) / λ = θ := by
  rw [f81_observable_ratio hλ.le hθ, f81_population_inverse (by positivity)]
  field_simp [hλ.ne']

/-- This includes t₁ = t₂, the zero-internal-edge/star boundary. -/
theorem f81_parameters_identified {λ θ η t₁ t₂ s₁ s₂ : ℝ}
    (hλ : 0 < λ) (hθ : 0 < θ) (hη : 0 < η)
    (h₁ : pairMode λ θ t₁ = pairMode λ η s₁)
    (h₂ : pairMode λ θ t₂ = pairMode λ η s₂)
    (h₃ : tripleMode λ θ t₁ t₂ = tripleMode λ η s₁ s₂) :
    θ = η ∧ t₁ = s₁ ∧ t₂ = s₂ := by
  have hp : θ = η := by
    rw [← f81_recover_population hλ hθ t₁ t₂,
      ← f81_recover_population hλ hη s₁ s₂, h₁, h₂, h₃]
  refine ⟨hp, ?_, ?_⟩
  · subst η
    have he := congrArg (recoverTime λ θ) h₁
    simpa only [recover_time hλ hθ] using he
  · subst η
    have he := congrArg (recoverTime λ θ) h₂
    simpa only [recover_time hλ hθ] using he

theorem f81_data_identified (π f : κ → ℝ) (hf : mean π f = 0)
    (hm₂ : mean π (fun i => (f i)^2) ≠ 0)
    (hm₃ : mean π (fun i => (f i)^3) ≠ 0)
    {λ θ η t₁ t₂ s₁ s₂ : ℝ} (hλ : 0 < λ) (hθ : 0 < θ) (hη : 0 < η)
    (h₁ : pairObservation π f λ θ t₁ = pairObservation π f λ η s₁)
    (h₂ : pairObservation π f λ θ t₂ = pairObservation π f λ η s₂)
    (h₃ : tripleObservation π f λ θ t₁ t₂ = tripleObservation π f λ η s₁ s₂) :
    θ = η ∧ t₁ = s₁ ∧ t₂ = s₂ := by
  apply f81_parameters_identified hλ hθ hη
  · have he := congrArg (fun x : ℝ => x / mean π (fun i => (f i)^2)) h₁
    simpa only [normalized_pair_observation π f hf hm₂ hλ.le hθ,
      normalized_pair_observation π f hf hm₂ hλ.le hη] using he
  · have he := congrArg (fun x : ℝ => x / mean π (fun i => (f i)^2)) h₂
    simpa only [normalized_pair_observation π f hf hm₂ hλ.le hθ,
      normalized_pair_observation π f hf hm₂ hλ.le hη] using he
  · have he := congrArg (fun x : ℝ => x / mean π (fun i => (f i)^3)) h₃
    simpa only [normalized_triple_observation π f hf hm₃ hλ.le hθ,
      normalized_triple_observation π f hf hm₃ hλ.le hη] using he

theorem one_rate_spectral_sum (U : Matrix κ κ ℝ) (k₀ : κ) (λ : ℝ)
    (horth : ∀ i j, ∑ k, U i k * U j k = if i = j then 1 else 0)
    (i j : κ) :
    (∑ k, U i k * (if k = k₀ then 0 else -λ) * U j k) =
      λ * (U i k₀ * U j k₀ - (if i = j then 1 else 0)) := by
  have he : ∀ k, U i k * (if k = k₀ then 0 else -λ) * U j k =
      -λ * (U i k * U j k) + (if k = k₀ then λ * U i k * U j k else 0) := by
    intro k
    by_cases hk : k = k₀ <;> simp [hk] <;> ring
  simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [horth]
  simp
  ring

/-- An irreducible reversible generator with only one nonzero rate is exactly F81.
Here the standard spectral theorem supplies its orthogonal eigenbasis and stationary zero mode. -/
theorem one_rate_generator (π : κ → ℝ) (hπ : ∀ i, 0 < π i)
    (U : Matrix κ κ ℝ) (k₀ : κ) (λ : ℝ)
    (horth : ∀ i j, ∑ k, U i k * U j k = if i = j then 1 else 0)
    (hzero : ∀ i, U i k₀ = Real.sqrt (π i)) (i j : κ) :
    unsymmetrize π
      (fun a b => ∑ k, U a k * (if k = k₀ then 0 else -λ) * U b k) i j =
      λ * (π j - if i = j then 1 else 0) := by
  dsimp [unsymmetrize]
  rw [one_rate_spectral_sum U k₀ λ horth, hzero, hzero]
  have hi := (Real.sqrt_pos.2 (hπ i)).ne'
  by_cases hij : i = j
  · subst j
    simp only [if_true]
    rw [← pow_two, Real.sq_sqrt (hπ i).le]
    field_simp [hi]
  · simp only [hij, if_false, sub_zero]
    calc
      _ = λ * (Real.sqrt (π j))^2 := by field_simp [hi]; ring
      _ = _ := by rw [Real.sq_sqrt (hπ j).le]

theorem normalized_f81_rate (π : κ → ℝ) (hπ : ∑ i, π i = 1) (λ : ℝ) :
    weightedRate π (fun i j => λ * (π j - if i = j then 1 else 0)) =
      λ * (1 - ∑ i, (π i)^2) := by
  unfold weightedRate
  simp only [if_true]
  have he : ∀ i, π i * (λ * (π i - 1)) = λ * (π i)^2 - λ * π i := by
    intro i
    ring
  simp_rw [he, Finset.sum_sub_distrib, ← Finset.mul_sum, hπ]
  ring

theorem f81_rate_from_normalization (π : κ → ℝ) (hπ : ∑ i, π i = 1) (λ : ℝ)
    (hn : weightedRate π (fun i j => λ * (π j - if i = j then 1 else 0)) = 1) :
    λ = 1 / (1 - ∑ i, (π i)^2) := by
  rw [normalized_f81_rate π hπ] at hn
  have hd : 1 - ∑ i, (π i)^2 ≠ 0 := by intro hz; rw [hz, mul_zero] at hn; norm_num at hn
  exact (eq_div_iff hd).2 hn

end ReversibleTimes
