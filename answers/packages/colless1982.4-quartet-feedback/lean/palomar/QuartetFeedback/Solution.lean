import QuartetFeedback.Defs

open scoped BigOperators
open QuartetFeedback

namespace QuartetFeedbackChallenge

/-- Lemma 1. Binary Fitch costs from the actual four possible internal labels. -/
theorem fitch_by_class (x : Character) (s : Split) :
    fitchCost s x = match classify x with
      | none => if constantPattern x then 0 else 1
      | some t => if t = s then 1 else 2 := by
  sorry

/-- Theorem 1. Length margin comparing the current split with a particular alternative. -/
theorem weighted_margin (xs : List Character) (t s : Split) (a b : ℝ) (hst : s ≠ t) :
    weightedLoss xs t s a b - weightedLoss xs t t a b =
      a * classCount xs t - b * classCount xs s := by
  sorry

/-- Theorem 1. The current split is kept precisely when every competitor meets the bound. -/
theorem retains_iff (counts : Split → ℕ) (t : Split) (a b : ℝ) :
    AllowedUpdate counts t t a b ↔ ∀ s : Split, s ≠ t →
      b * counts s ≤ a * counts t := by
  constructor
  · intro h s hst
    have hle := h.1 s
    simpa [reward, hst] using hle
  · intro h
    constructor
    · intro s
      by_cases hst : s = t
      · simp [hst]
      · simpa [reward, hst] using h s hst
    · intro _
      rfl

/-- Theorem 1. Any change moves to an empirical maximizer, which the next update retains. -/
theorem one_change (counts : Split → ℕ) (t s : Split) (a b : ℝ)
    (hb : 0 ≤ b) (hba : b ≤ a) (hst : s ≠ t)
    (hstep : AllowedUpdate counts t s a b) :
    (∀ r : Split, counts r ≤ counts s) ∧ AllowedUpdate counts s s a b := by
  sorry

/-- Theorem 2. For a fixed target under the composite no-preference null. -/
theorem heldout_level (n : ℕ) (p : Option Split → ℝ) (t : Split) (alpha : ℝ)
    (hp₀ : ∀ c, 0 ≤ p c) (hp₁ : ∑ c : Option Split, p c = 1)
    (ha₀ : 0 < alpha) (ha₁ : alpha < 1) (hnull : FailsPreference p t) :
    certificateMass n p t alpha ≤ alpha := by
  sorry

/-- Theorem 2. Independent training with an arbitrary finite training experiment and selector. -/
theorem training_selected_level {H : Type*} [Fintype H] (n : ℕ)
    (p : Option Split → ℝ) (training : H → ℝ) (choose : H → Split) (alpha : ℝ)
    (hp₀ : ∀ c, 0 ≤ p c) (hp₁ : ∑ c : Option Split, p c = 1)
    (ht₀ : ∀ h, 0 ≤ training h) (ht₁ : ∑ h : H, training h = 1)
    (ha₀ : 0 < alpha) (ha₁ : alpha < 1) :
    trainingErrorMass n p training choose alpha ≤ alpha := by
  sorry

/-- Theorem 3. Exact split preference with common pendant flip probability. -/
theorem equal_pendant_gap (t s : Split) (q u : ℝ) (hst : s ≠ t)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1 / 2) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1 / 2) :
    cfnClassMass t t q u - cfnClassMass t s q u = u * (1 - 2 * q)^2 := by
  sorry

end QuartetFeedbackChallenge
