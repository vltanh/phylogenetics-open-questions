module

public import CriticalFID.Bridges

@[expose] public section

namespace CriticalFIDChallenge

open CriticalFID

/-- Detailed balance makes the stationary-letter ratio independent of edge orientation. -/
theorem letter_factor_reversal {A : Type} (eq : A → ℝ) (p : A → A → ℝ)
    (positive : ∀ a, 0 < eq a) (balance : ∀ a b, eq a * p a b = eq b * p b a)
    (a b : A) : letterFactor eq p a b = letterFactor eq p b a := by
  unfold letterFactor
  exact (div_eq_div_iff (positive b).ne' (positive a).ne').2
    (by simpa only [mul_comm] using balance a b)

/-- Orienting the pair bridge and its matched-letter factor in reverse gives the same weight. -/
theorem edge_factor_reversal {A : Type} (eq : A → ℝ) (p : A → A → ℝ)
    (positive : ∀ a, 0 < eq a) (balance : ∀ a b, eq a * p a b = eq b * p b a)
    (x γ : ℝ) (hx : 0 < x) (hγ : 1 ≤ γ) (h : Matching) (n m : ℕ) (a b : A) :
    bridge x γ h n m * letterFactor eq p a b =
      bridge x γ (transpose h) m n * letterFactor eq p b a := by
  rw [bridge, bridge, homology_weight_reversal x γ hx hγ h n m,
    (normalizer_reversal x γ hx hγ n m).2, letter_factor_reversal eq p positive balance a b]

/-- The labelled arm swap exchanges the times and is its own reverse. -/
theorem nni_swap_involution (s : Attachments) : swapArms (swapArms s) = s := by
  cases s
  rfl

/-- The product of the affected bridges cancels against the reverse and forward draws. -/
theorem affected_bridge_cancellation (p p' s s' f r unchanged oldEdges newEdges : ℝ)
    (hp : 0 < p) (hs : 0 < s) (hf : 0 < f)
    (hu : 0 < unchanged) (ho : 0 < oldEdges) (hn : 0 < newEdges) :
    fullRatio p p' s s' f r unchanged oldEdges newEdges = (p' * s' * r)/(p*s*f) := by
  unfold fullRatio
  field_simp [hp.ne', hs.ne', hf.ne', hu.ne', ho.ne', hn.ne']

end CriticalFIDChallenge
