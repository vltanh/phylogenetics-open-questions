import CriticalFID.Defs

namespace CriticalFIDChallenge

open CriticalFID

/-- Table 1. Positive exposure and mean at least one give positive transitions. -/
theorem transition_positive (x γ : ℝ) (hx : 0 < x) (hγ : 1 ≤ γ) (a b : State) :
    0 < transition x γ a b := by
  sorry

/-- Theorem 1. Paths between flanks have symmetric gap-count weights. -/
theorem gap_weight_reversal (x γ : ℝ) (hx : 0 < x) (hγ : 1 ≤ γ) (a b : ℕ) :
    gapWeight x γ a b = gapWeight x γ b a := by
  sorry

/-- Theorem 1. Reversal preserves the path weight of a specified matching. -/
theorem homology_weight_reversal (x γ : ℝ) (hx : 0 < x) (hγ : 1 ≤ γ)
    (h : Matching) (n m : ℕ) :
    homologyWeight x γ h n m = homologyWeight x γ (transpose h) m n := by
  sorry

/-- Theorem 1. The fixed-length normalizing mass is positive and symmetric. -/
theorem normalizer_reversal (x γ : ℝ) (hx : 0 < x) (hγ : 1 ≤ γ) (n m : ℕ) :
    0 < normalizer x γ n m ∧ normalizer x γ n m = normalizer x γ m n := by
  sorry

/-- Theorem 2. The stationary-letter edge factor is independent of its orientation. -/
theorem letter_factor_reversal {A : Type} (eq : A → ℝ) (p : A → A → ℝ)
    (positive : ∀ a, 0 < eq a) (balance : ∀ a b, eq a * p a b = eq b * p b a)
    (a b : A) : letterFactor eq p a b = letterFactor eq p b a := by
  sorry

/-- Theorems 1–2. The combined bridge and a matched-site factor reverse together. -/
theorem edge_factor_reversal {A : Type} (eq : A → ℝ) (p : A → A → ℝ)
    (positive : ∀ a, 0 < eq a) (balance : ∀ a b, eq a * p a b = eq b * p b a)
    (x γ : ℝ) (hx : 0 < x) (hγ : 1 ≤ γ) (h : Matching) (n m : ℕ) (a b : A) :
    bridge x γ h n m * letterFactor eq p a b =
      bridge x γ (transpose h) m n * letterFactor eq p b a := by
  sorry

/-- Section 4. The labelled NNI witness carries the arm times and reverses itself. -/
theorem nni_swap_involution (s : Attachments) : swapArms (swapArms s) = s := by
  sorry

/-- Theorem 3. Changed edge weights cancel against the reciprocal bridge draws. -/
theorem affected_bridge_cancellation (p p' s s' f r unchanged oldEdges newEdges : ℝ)
    (hp : 0 < p) (hs : 0 < s) (hf : 0 < f)
    (hu : 0 < unchanged) (ho : 0 < oldEdges) (hn : 0 < newEdges) :
    fullRatio p p' s s' f r unchanged oldEdges newEdges = (p' * s' * r)/(p*s*f) := by
  sorry

end CriticalFIDChallenge
