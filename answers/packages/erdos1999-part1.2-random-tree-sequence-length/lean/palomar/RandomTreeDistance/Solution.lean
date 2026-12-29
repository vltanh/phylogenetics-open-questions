import RandomTreeDistance.Main

open Filter RandomTreeDistance

namespace RandomTreeDistanceChallenge

theorem distance_defined_iff {sites : ℕ} (x : Pattern sites) (hs : 0 < sites) :
    empiricalDistance x ≠ none ↔ sites < 2 * agreeCount x := RandomTreeDistance.distance_defined_iff x hs

theorem likelihood_moments (sites : ℕ) (r : ℝ) :
    fairExpectation sites (likelihood r) = 1 ∧
    fairExpectation sites (fun x => likelihood r x ^ 2) = (1 + r ^ 2) ^ sites := RandomTreeDistance.likelihood_moments sites r

theorem pair_probability_upper (sites : ℕ) (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    positiveProbability sites r ≤ upper sites r := RandomTreeDistance.pair_probability_upper sites r hr₀ hr₁

theorem conditional_upper (exp : Experiment) (f : ℕ → ℝ) (n sites : ℕ)
    (t : Fin (exp.modelCount n)) (hs : 0 < sites) (hf₀ : 0 < f n) (hf₁ : f n < 1 / 2)
    (hcor : exp.correlationBound f) :
    exp.success n t sites ≤ min 1 (upper sites ((1 - 2 * f n) ^ exp.diameter n t)) := RandomTreeDistance.conditional_upper exp f n sites t hs hf₀ hf₁ hcor

theorem joint_probability_upper (exp : Experiment) (f : ℕ → ℝ) (n sites : ℕ)
    (hs : 0 < sites) (hf₀ : 0 < f n) (hf₁ : f n < 1 / 2) (hcor : exp.correlationBound f)
    (d η : ℝ) (hd : 0 ≤ d) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1)
    (short : exp.shortMass n d ≤ η) :
    exp.jointSuccess n sites ≤ (1 + η) / 2 +
      (1 / 2) * Real.sqrt ((1 + Real.exp (-2 * rateExponent (f n) * d)) ^ sites - 1) := RandomTreeDistance.joint_probability_upper exp f n sites hs hf₀ hf₁ hcor d η hd hη₀ hη₁ short

theorem joint_sample_lower (exp : Experiment) (f : ℕ → ℝ) (n sites : ℕ)
    (hs : 0 < sites) (hf₀ : 0 < f n) (hf₁ : f n < 1 / 2) (hcor : exp.correlationBound f)
    (d η ε : ℝ) (hd : 0 ≤ d) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1)
    (short : exp.shortMass n d ≤ η) (hgap : η < 1 - 2 * ε)
    (hconfidence : 1 - ε ≤ exp.jointSuccess n sites) :
    Real.exp (2 * rateExponent (f n) * d) * Real.log (1 + (1 - 2 * ε - η) ^ 2) ≤ (sites : ℝ) := RandomTreeDistance.joint_sample_lower exp f n sites hs hf₀ hf₁ hcor d η ε hd hη₀ hη₁ short hgap hconfidence

theorem uniform_fixed_confidence (exp : Experiment) (f g ε : ℝ) (hf₀ : 0 < f)
    (hfg : f ≤ g) (hg₁ : g < 1 / 2) (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (hcor : exp.correlationBound (fun _ => f))
    (hsufficient : exp.sufficientBound (fun _ => f) (fun _ => g))
    (hdiam : exp.uniformDiameterFacts) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ (n : ℕ) in atTop, ∀ sites : ℕ, 0 < sites →
      (1 - ε ≤ exp.jointSuccess n sites → Real.exp (c * Real.sqrt n) ≤ (sites : ℝ)) ∧
      (Real.exp (C * Real.sqrt n) ≤ (sites : ℝ) → 1 - ε ≤ exp.jointSuccess n sites) := RandomTreeDistance.uniform_fixed_confidence exp f g ε hf₀ hfg hg₁ hε₀ hε₁ hcor hsufficient hdiam

theorem uniform_consistency_iff (exp : Experiment) (f g : ℝ) (hf₀ : 0 < f)
    (hfg : f ≤ g) (hg₁ : g < 1 / 2) (samples : ℕ → ℕ) (hsites : ∀ n, 0 < samples n)
    (hcor : exp.correlationBound (fun _ => f))
    (hsufficient : exp.sufficientBound (fun _ => f) (fun _ => g))
    (hdiam : exp.uniformDiameterFacts) :
    Tendsto (fun n : ℕ => exp.jointSuccess n (samples n)) atTop (nhds 1) ↔
      Tendsto (fun n : ℕ => Real.log (samples n) / Real.sqrt n) atTop atTop := RandomTreeDistance.uniform_consistency_iff exp f g hf₀ hfg hg₁ samples hsites hcor hsufficient hdiam

theorem yule_polynomial_bounds (exp : Experiment) (f g : ℝ) (hf₀ : 0 < f)
    (hfg : f ≤ g) (hg₁ : g < 1 / 2)
    (hcor : exp.correlationBound (fun _ => f))
    (hsufficient : exp.sufficientBound (fun _ => f) (fun _ => g))
    (hdiam : exp.yuleDiameterFacts) :
    ∃ a A : ℝ, 0 < a ∧ 0 < A ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ (n : ℕ) in atTop, ∀ sites : ℕ, 0 < sites →
        (sites : ℝ) ≤ Real.exp (a * Real.log n) → exp.jointSuccess n sites ≤ 1 / 2 + ε) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ (n : ℕ) in atTop, ∀ sites : ℕ, 0 < sites →
        Real.exp (A * Real.log n) ≤ (sites : ℝ) → 1 - ε ≤ exp.jointSuccess n sites) := RandomTreeDistance.yule_polynomial_bounds exp f g hf₀ hfg hg₁ hcor hsufficient hdiam

theorem variable_rate_bounds (uniform yule : Experiment) (ε : ℝ)
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (hcor : uniform.correlationBound (fun n => 1 / Real.log n))
    (huniformUpper : uniform.sufficientBound (fun n => 1 / Real.log n)
      (fun n => Real.log (Real.log n) / Real.log n))
    (hyuleUpper : yule.sufficientBound (fun n => 1 / Real.log n)
      (fun n => Real.log (Real.log n) / Real.log n))
    (huniform : uniform.uniformDiameterFacts) (hyule : yule.yuleDiameterFacts) :
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ (n : ℕ) in atTop, ∀ sites : ℕ, 0 < sites →
      (1 - ε ≤ uniform.jointSuccess n sites →
        Real.exp (c * Real.sqrt n / Real.log n) ≤ (sites : ℝ)) ∧
      (Real.exp (C * Real.sqrt n * Real.log (Real.log n) / Real.log n) ≤ (sites : ℝ) →
        1 - ε ≤ uniform.jointSuccess n sites)) ∧
    (∃ A : ℝ, 0 < A ∧ ∀ η : ℝ, 0 < η → ∀ᶠ (n : ℕ) in atTop, ∀ sites : ℕ, 0 < sites →
      Real.exp (A * Real.log (Real.log n)) ≤ (sites : ℝ) → 1 - η ≤ yule.jointSuccess n sites) := RandomTreeDistance.variable_rate_bounds uniform yule ε hε₀ hε₁ hcor huniformUpper hyuleUpper huniform hyule

/-- Lemma 4, nearby attachments with diverging mutual separations. -/
theorem spacedLeaves {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedTree V) (a b : V) (m : ℕ) (B s : ℝ)
    (hm : 0 < m) (hab : a ≠ b)
    (hd : T.distance a b = T.diameter) (hs : s ≤ T.diameter)
    (hB : 0 < B) (hstep : B < s / (2 * m + 2))
    (hbound : ∀ S ∈ T.splits, T.length S ≤ B) :
    ∃ u : Fin m → V, ∀ i : Fin m,
      let q := s / (2 * m + 2)
      ((i.val : ℝ) + 1) * q ≤ T.attachment a b (u i) ∧
      T.attachment a b (u i) ≤ ((i.val : ℝ) + 1) * q + B ∧
      T.diameter - s / 2 - B ≤ T.distance (u i) b ∧
      ∀ j : Fin m, i ≠ j → q - B ≤ T.distance (u i) (u j) := by
  apply RandomTreeDistance.spacedLeaves
  all_goals assumption

/-- Theorem 5, uniform vanishing even when the number of sites stays bounded. -/
theorem farDiameterSaturation (B : ℝ) (hB : 0 < B) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ,
      ∀ (n : ℕ) (T : WeightedTree (Fin (n + 4))) (k : ℕ), 0 < k →
        (∀ S ∈ T.splits, T.length S ≤ B) → R ≤ T.diameter - Real.log k / 2 →
        T.allFiniteProbability k ≤ ε := by
  apply RandomTreeDistance.farDiameterSaturation
  all_goals assumption

/-- Theorem 5, the sufficient finite-matrix accuracy event. -/
theorem weightedAccuracy {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedTree V) (k : ℕ) (a : ℝ) (hn : 4 ≤ Fintype.card V) (hk : 0 < k) (ha : 0 < a)
    (hbound : ∀ S ∈ T.splits, a ≤ T.length S) :
    1 - recoveryFailureBound (Fintype.card V) k a T.diameter ≤ T.goodMatrixProbability k a := by
  apply RandomTreeDistance.weightedAccuracy
  all_goals assumption

/-- Corollary 6, passage from the conditional buffer to a diameter law.
    The continuity hypothesis is localized to the threshold. -/
theorem weightedLimit (E : WeightedExperiment) (hE : E.thresholdBounds)
    (k : ℕ → ℕ) (s : ℕ → ℝ) (F : ℝ → ℝ) (c : ℝ) (hk : ∀ n, 0 < k n)
    (hs : Tendsto s atTop atTop)
    (hbuffer : Tendsto (fun n : ℕ =>
      (Real.log (Real.log n) + 2 * |Real.log (min 1 (E.minLength n))|) / s n) atTop (nhds 0))
    (hscale : Tendsto (fun n : ℕ => Real.log (k n) / s n) atTop (nhds c))
    (hF : ContinuousAt F c)
    (hdiam : ∀ d : ℝ, ContinuousAt F d →
      Tendsto (fun n => E.shortMass n (d * s n)) atTop (nhds (F d)))
    (hleft : ∀ η : ℝ, 0 < η → ∃ d ∈ Set.Ioo (c - η) c, ContinuousAt F d)
    (hright : ∀ η : ℝ, 0 < η → ∃ d ∈ Set.Ioo c (c + η), ContinuousAt F d) :
    Tendsto (fun n => E.jointSuccess n (k n)) atTop (nhds (F c)) := by
  apply RandomTreeDistance.weightedLimit
  all_goals assumption

/-- Theorem 7, the uniform-law consequence once the excursion diameter law
    is supplied by the conditioned contour theorem. -/
theorem uniformSharpCurve (E : WeightedExperiment) (hE : E.thresholdBounds)
    (k : ℕ → ℕ) (F : ℝ → ℝ) (c μ a : ℝ) (hk : ∀ n, 0 < k n)
    (hμ : 0 < μ) (ha : 0 < a) (hmin : ∀ n, a ≤ E.minLength n)
    (hc : Tendsto (fun n : ℕ => Real.log (k n) / Real.sqrt n) atTop (nhds c))
    (hF : Continuous F)
    (hdiam : ∀ d : ℝ, Tendsto (fun n => E.shortMass n (d * Real.sqrt n)) atTop
      (nhds (F (d / (4 * Real.sqrt 2 * μ))))) :
    Tendsto (fun n => E.jointSuccess n (k n)) atTop
      (nhds (F (c / (4 * Real.sqrt 2 * μ)))) := by
  apply RandomTreeDistance.uniformSharpCurve
  all_goals assumption

/-- Theorem 8, both sides of the Yule exponent, given the weighted
    branching-random-walk diameter law. -/
theorem yuleSharpExponent (E : WeightedExperiment) (hE : E.thresholdBounds)
    (k : ℕ → ℕ) (c v a : ℝ) (hk : ∀ n, 0 < k n) (hv : 0 < v)
    (ha : 0 < a) (hmin : ∀ n, a ≤ E.minLength n)
    (hc : Tendsto (fun n : ℕ => Real.log (k n) / Real.log n) atTop (nhds c))
    (hdiam : ∀ d : ℝ, d ≠ 4 * v →
      Tendsto (fun n => E.shortMass n (d * Real.log n)) atTop
        (nhds (if d < 4 * v then 0 else 1))) :
    (c < 4 * v → Tendsto (fun n => E.jointSuccess n (k n)) atTop (nhds 0)) ∧
    (4 * v < c → Tendsto (fun n => E.jointSuccess n (k n)) atTop (nhds 1)) := by
  apply RandomTreeDistance.yuleSharpExponent
  all_goals assumption

end RandomTreeDistanceChallenge
