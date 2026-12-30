module

public import ReversibleTimes.Moments

@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace ReversibleTimes

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem pair_observation_exact (π f : κ → ℝ) (hf : mean π f = 0)
    {decay θ : ℝ} (hdecay : 0 ≤ decay) (hθ : 0 < θ) (t : ℝ) :
    pairObservation π f decay θ t =
      mean π (fun i => (f i)^2) * pairMode decay θ t := by
  have hg : ∀ x : ℝ, mean π (fun r => (transport π decay (t + x) f r)^2) =
      (Real.exp (-2 * decay * t) * mean π (fun i => (f i)^2)) *
        Real.exp (-(2 * decay) * x) := by
    intro x
    simp_rw [transport_centered π f hf, mul_pow]
    rw [mean_const_mul, pow_two, ← Real.exp_add,
      show -decay * (t + x) + -decay * (t + x) = -2 * decay * t + -(2 * decay) * x by ring,
      Real.exp_add]
    ring
  unfold pairObservation
  simp_rw [hg]
  have he : (fun x : ℝ =>
      coalescentRate θ * Real.exp (-coalescentRate θ * x) *
        ((Real.exp (-2 * decay * t) * mean π (fun i => (f i)^2)) *
          Real.exp (-(2 * decay) * x))) =
      (fun x => (Real.exp (-2 * decay * t) * mean π (fun i => (f i)^2)) *
        (coalescentRate θ * Real.exp (-coalescentRate θ * x) *
          Real.exp (-(2 * decay) * x))) := by funext x; ring
  rw [he, integral_const_mul]
  calc
    _ = mean π (fun i => (f i)^2) * pairHistory decay θ t := by
      dsimp [pairHistory, tailTransform]
      ring
    _ = _ := by rw [pair_history_exact hdecay hθ]

theorem normalized_pair_observation (π f : κ → ℝ) (hf : mean π f = 0)
    (hm : mean π (fun i => (f i)^2) ≠ 0)
    {decay θ : ℝ} (hdecay : 0 ≤ decay) (hθ : 0 < θ) (t : ℝ) :
    pairObservation π f decay θ t / mean π (fun i => (f i)^2) = pairMode decay θ t := by
  rw [pair_observation_exact π f hf hdecay hθ]
  field_simp [hm]

theorem normalized_triple_observation (π f : κ → ℝ) (hf : mean π f = 0)
    (hm : mean π (fun i => (f i)^3) ≠ 0)
    {decay θ : ℝ} (hdecay : 0 ≤ decay) (hθ : 0 < θ) (t₁ t₂ : ℝ) :
    tripleObservation π f decay θ t₁ t₂ / mean π (fun i => (f i)^3) =
      tripleMode decay θ t₁ t₂ := by
  rw [triple_observation_exact π f hf hdecay hθ]
  field_simp [hm]

theorem triple_mode_pos {decay θ : ℝ} (hdecay : 0 ≤ decay) (hθ : 0 < θ) (t₁ t₂ : ℝ) :
    0 < tripleMode decay θ t₁ t₂ := by
  unfold tripleMode
  exact div_pos (Real.exp_pos _) (by positivity)

theorem f81_observable_ratio {decay θ : ℝ} (hdecay : 0 ≤ decay) (hθ : 0 < θ) (t₁ t₂ : ℝ) :
    tripleRatio (pairMode decay θ t₁) (pairMode decay θ t₂) (tripleMode decay θ t₁ t₂) =
      f81Ratio (θ * decay) := by
  have hd : 1 + θ * decay ≠ 0 := by positivity
  have hh : 1 + θ * decay / 2 ≠ 0 := by positivity
  have he : Real.exp (-2 * decay * t₁) * (Real.exp (-2 * decay * t₂))^2 =
      (Real.exp (-decay * (t₁ + 2 * t₂)))^2 := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add, pow_two, ← Real.exp_add]
    congr 1
    ring
  have hfactor (u v w d h : ℝ) (hw : w ≠ 0) (hd : d ≠ 0) (hh : h ≠ 0) :
      ((u / d) * (v / d)^2) / (w / (h * d))^2 =
        (u * v^2 / w^2) * (h^2 / d) := by
    field_simp [hw, hd, hh]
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

theorem f81_recover_population {decay θ : ℝ} (hdecay : 0 < decay) (hθ : 0 < θ) (t₁ t₂ : ℝ) :
    recoverScaledPopulation
      (tripleRatio (pairMode decay θ t₁) (pairMode decay θ t₂) (tripleMode decay θ t₁ t₂)) / decay = θ := by
  rw [f81_observable_ratio hdecay.le hθ, f81_population_inverse (by positivity)]
  field_simp [hdecay.ne']

/-- This includes t₁ = t₂, the zero-internal-edge/star boundary. -/
theorem f81_parameters_identified {decay θ η t₁ t₂ s₁ s₂ : ℝ}
    (hdecay : 0 < decay) (hθ : 0 < θ) (hη : 0 < η)
    (h₁ : pairMode decay θ t₁ = pairMode decay η s₁)
    (h₂ : pairMode decay θ t₂ = pairMode decay η s₂)
    (h₃ : tripleMode decay θ t₁ t₂ = tripleMode decay η s₁ s₂) :
    θ = η ∧ t₁ = s₁ ∧ t₂ = s₂ := by
  have hp : θ = η := by
    rw [← f81_recover_population hdecay hθ t₁ t₂,
      ← f81_recover_population hdecay hη s₁ s₂, h₁, h₂, h₃]
  refine ⟨hp, ?_, ?_⟩
  · subst η
    have he := congrArg (recoverTime decay θ) h₁
    simpa only [recover_time hdecay hθ] using he
  · subst η
    have he := congrArg (recoverTime decay θ) h₂
    simpa only [recover_time hdecay hθ] using he

theorem f81_data_identified (π f : κ → ℝ) (hf : mean π f = 0)
    (hm₂ : mean π (fun i => (f i)^2) ≠ 0)
    (hm₃ : mean π (fun i => (f i)^3) ≠ 0)
    {decay θ η t₁ t₂ s₁ s₂ : ℝ} (hdecay : 0 < decay) (hθ : 0 < θ) (hη : 0 < η)
    (h₁ : pairObservation π f decay θ t₁ = pairObservation π f decay η s₁)
    (h₂ : pairObservation π f decay θ t₂ = pairObservation π f decay η s₂)
    (h₃ : tripleObservation π f decay θ t₁ t₂ = tripleObservation π f decay η s₁ s₂) :
    θ = η ∧ t₁ = s₁ ∧ t₂ = s₂ := by
  apply f81_parameters_identified hdecay hθ hη
  · have he := congrArg (fun x : ℝ => x / mean π (fun i => (f i)^2)) h₁
    simpa only [normalized_pair_observation π f hf hm₂ hdecay.le hθ,
      normalized_pair_observation π f hf hm₂ hdecay.le hη] using he
  · have he := congrArg (fun x : ℝ => x / mean π (fun i => (f i)^2)) h₂
    simpa only [normalized_pair_observation π f hf hm₂ hdecay.le hθ,
      normalized_pair_observation π f hf hm₂ hdecay.le hη] using he
  · have he := congrArg (fun x : ℝ => x / mean π (fun i => (f i)^3)) h₃
    simpa only [normalized_triple_observation π f hf hm₃ hdecay.le hθ,
      normalized_triple_observation π f hf hm₃ hdecay.le hη] using he

theorem one_rate_spectral_sum (U : Matrix κ κ ℝ) (k₀ : κ) (decay : ℝ)
    (horth : ∀ i j, ∑ k, U i k * U j k = if i = j then 1 else 0)
    (i j : κ) :
    (∑ k, U i k * (if k = k₀ then 0 else -decay) * U j k) =
      decay * (U i k₀ * U j k₀ - (if i = j then 1 else 0)) := by
  have he : ∀ k, U i k * (if k = k₀ then 0 else -decay) * U j k =
      -decay * (U i k * U j k) + (if k = k₀ then decay * U i k * U j k else 0) := by
    intro k
    by_cases hk : k = k₀ <;> simp [hk] <;> ring
  simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [horth]
  by_cases hij : i=j <;> simp [hij] <;> ring

/-- An irreducible reversible generator with only one nonzero rate is exactly F81.
Here the standard spectral theorem supplies its orthogonal eigenbasis and stationary zero mode. -/
theorem one_rate_generator (π : κ → ℝ) (hπ : ∀ i, 0 < π i)
    (U : Matrix κ κ ℝ) (k₀ : κ) (decay : ℝ)
    (horth : ∀ i j, ∑ k, U i k * U j k = if i = j then 1 else 0)
    (hzero : ∀ i, U i k₀ = Real.sqrt (π i)) (i j : κ) :
    unsymmetrize π
      (fun a b => ∑ k, U a k * (if k = k₀ then 0 else -decay) * U b k) i j =
      decay * (π j - if i = j then 1 else 0) := by
  dsimp [unsymmetrize]
  rw [one_rate_spectral_sum U k₀ decay horth, hzero, hzero]
  have hi := (Real.sqrt_pos.2 (hπ i)).ne'
  by_cases hij : i = j
  · subst j
    simp only [ite_true]
    rw [← pow_two, Real.sq_sqrt (hπ i).le]
    field_simp [hi]
  · simp only [hij, ite_false, sub_zero]
    calc
      _ = decay * (Real.sqrt (π j))^2 := by field_simp [hi]
      _ = _ := by rw [Real.sq_sqrt (hπ j).le]

theorem normalized_f81_rate (π : κ → ℝ) (hπ : ∑ i, π i = 1) (decay : ℝ) :
    weightedRate π (fun i j => decay * (π j - if i = j then 1 else 0)) =
      decay * (1 - ∑ i, (π i)^2) := by
  unfold weightedRate
  simp only [ite_true]
  have he : ∀ i, π i * (decay * (π i - 1)) = decay * (π i)^2 - decay * π i := by
    intro i
    ring
  simp_rw [he, Finset.sum_sub_distrib, ← Finset.mul_sum, hπ]
  ring

theorem f81_rate_from_normalization (π : κ → ℝ) (hπ : ∑ i, π i = 1) (decay : ℝ)
    (hn : weightedRate π (fun i j => decay * (π j - if i = j then 1 else 0)) = 1) :
    decay = 1 / (1 - ∑ i, (π i)^2) := by
  rw [normalized_f81_rate π hπ] at hn
  have hd : 1 - ∑ i, (π i)^2 ≠ 0 := by intro hz; rw [hz, mul_zero] at hn; norm_num at hn
  exact (eq_div_iff hd).2 hn

end ReversibleTimes
