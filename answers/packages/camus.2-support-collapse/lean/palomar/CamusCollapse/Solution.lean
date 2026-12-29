import CamusCollapse.Defs

open CamusCollapse

namespace CamusCollapseChallenge

theorem two_label_contamination (t η : ℝ) (p : Vector)
    (ht₀ : 0 ≤ t) (ht₁ : t < 1) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1)
    (hp : distribution p) (h12 : p 1 ≤ p 0) (h23 : p 2 < p 1)
    (hgap : 0 < gap t p 1 2) :
    stableUnder t p η {0, 1} ↔ η < gap t p 1 2 / (gap t p 1 2 + 1 + t) := by
  sorry

theorem one_label_contamination (t η w : ℝ) (p : Vector)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1)
    (hp : distribution p) (h12 : w < p 0) (hw₁ : p 1 = w) (hw₂ : p 2 = w) :
    stableUnder t p η {0} ↔
      η < (1 - η) * (p 0 - w) ∧ (1 - t) * η ≤ 2 * t * (1 - η) * w := by
  sorry

theorem cutoff_retention_odds (η a b τ : ℝ)
    (hη₀ : 0 < η) (hη₁ : η < 1) (ha : 0 < a) (hb : 0 ≤ b)
    (hτ₀ : 0 < τ) (hτ₁ : τ < 1) :
    retainedError η a b < τ ↔ b / a < τ / (1 - τ) * ((1 - η) / η) := by
  sorry

theorem opposite_calibrated_examples :
    networkLaw = trueLaw ∧
    keepAlways (estimated helpHigh helpWrong) {0} ∧ keepAlways helpHigh {0, 1} ∧
    keepAlways (estimated harmHigh harmWrong) {0, 1} ∧ keepAlways harmHigh {0} := by
  sorry

end CamusCollapseChallenge
