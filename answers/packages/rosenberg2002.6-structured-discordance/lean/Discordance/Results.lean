import Discordance.Defs

open scoped BigOperators

noncomputable section

namespace Discordance

theorem coupling_mismatch_lower {T : Type*} [Fintype T] [DecidableEq T]
    (x : T → T → ℝ) (k q p : T → ℝ)
    (hc : coupling x q p) (hk : ∀ t, k t ≤ q t) :
    positiveExcess k p ≤ mismatch x := by
  sorry

theorem attain_mandatory_mismatch {T : Type*} [Fintype T] [DecidableEq T]
    (k p : T → ℝ) (hp : probLaw p)
    (hk : ∀ t, 0 ≤ k t) (hks : ∑ t, k t ≤ 1) :
    ∃ q : T → ℝ, ∃ x : T → T → ℝ,
      (∀ t, k t ≤ q t) ∧ coupling x q p ∧
      mismatch x = positiveExcess k p := by
  sorry

theorem sharp_bounded_exchange {T : Type*} [Fintype T] [DecidableEq T]
    (a b p : T → ℝ) (ha : probLaw a) (hb : probLaw b) (hp : probLaw p)
    {R γ E : ℝ} (hR : 0 ≤ R ∧ R < 1) (hγ : 0 ≤ γ ∧ γ ≤ 1) :
    (∃ ρ : ℝ, ∃ c : T → ℝ, ∃ x : T → T → ℝ,
      (0 ≤ ρ ∧ ρ ≤ R) ∧ probLaw c ∧ coupling x (observedTruth ρ γ a b c) p ∧
      mismatch x ≤ E) ↔ positiveExcess (mandatory R γ a b) p ≤ E := by
  sorry

theorem binary_concordance_interval {p m R E : ℝ}
    (hp : 0 ≤ p ∧ p ≤ 1) (hm : 0 ≤ m ∧ m ≤ 1)
    (hR : 0 ≤ R ∧ R ≤ 1) (hE : 0 ≤ E) :
    max 0 ((1 - R) * m - p) + max 0 ((1 - R) * (1 - m) - (1 - p)) ≤ E ↔
    p - R - E ≤ (1 - R) * m ∧ (1 - R) * m ≤ p + E := by
  sorry

theorem exposure_increment (A B C ρ z z₀ : ℝ) (j : ℕ) :
    exposed A B C ρ z z₀ (j+1) - exposed A B C ρ z z₀ j =
      (1 - ρ) * z₀ * z ^ j * (1 - z) * (B - A) := by
  sorry

theorem three_exposure_decay (A B C ρ z z₀ : ℝ)
    (hcontrast : (1 - ρ) * z₀ * (1 - z) * (B-A) ≠ 0) :
    (exposed A B C ρ z z₀ 2 - exposed A B C ρ z z₀ 1) /
      (exposed A B C ρ z z₀ 1 - exposed A B C ρ z z₀ 0) = z := by
  sorry

theorem two_exposure_alias (A B C ρ z newZ : ℝ) (hz : newZ ≠ 1)
    (newρ : ℝ) (hρ : newρ = 1 - (1 - ρ) * (1 - z) / (1 - newZ))
    (hnz : newρ ≠ 0) (newC : ℝ)
    (hc : newC = (exposed A B C ρ z 1 0 - (1 - newρ) * A) / newρ) :
    ∀ j : Fin 2,
      exposed A B C ρ z 1 j.val = exposed A B newC newρ newZ 1 j.val := by
  sorry

theorem positive_exposure_ratio_interval {d₁ d₂ h x y : ℝ}
    (h₀ : 0 ≤ h) (hd : 2*h < d₁)
    (hx : |x-d₁| ≤ 2*h) (hy : |y-d₂| ≤ 2*h) (hypos : 0 ≤ y) :
    (d₂-2*h)/(d₁+2*h) ≤ y/x ∧ y/x ≤ (d₂+2*h)/(d₁-2*h) := by
  sorry

end Discordance
