import PoMoLie.Main

namespace PoMoLieChallenge
open PoMoLie

theorem commutator_second {K m : ℕ} (hm : 1 ≤ m) (r : Fin (m + 1) → ℝ)
    (d₁ d₂ : ℝ) (μ₁ μ₂ : MutationRates K) (e : AllelePair K) :
    commutator (generator r d₁ μ₁) (generator r d₂ μ₂)
      (fixed e.val.1) (poly e ⟨1, by omega⟩) =
        (d₂ * μ₁ e.val.1 e.val.2 - d₁ * μ₂ e.val.1 e.val.2) * r 0 := by
  exact PoMoLie.commutator_second hm r d₁ d₂ μ₁ μ₂ e

theorem commutator_penultimate {K m : ℕ} (hm : 1 ≤ m) (r : Fin (m + 1) → ℝ)
    (d₁ d₂ : ℝ) (μ₁ μ₂ : MutationRates K) (e : AllelePair K) :
    commutator (generator r d₁ μ₁) (generator r d₂ μ₂)
      (fixed e.val.2) (poly e ⟨m - 1, by omega⟩) =
        (d₂ * μ₁ e.val.2 e.val.1 - d₁ * μ₂ e.val.2 e.val.1) *
          r ⟨m, by omega⟩ := by
  exact PoMoLie.commutator_penultimate hm r d₁ d₂ μ₁ μ₂ e

theorem no_lie_extension {K m : ℕ} (hm : 1 ≤ m) (r : Fin (m + 1) → ℝ)
    (d₁ d₂ : ℝ) (μ₁ μ₂ : MutationRates K) (e : AllelePair K)
    (hr : r 0 ≠ 0)
    (hμ : d₂ * μ₁ e.val.1 e.val.2 ≠ d₁ * μ₂ e.val.1 e.val.2) :
    ¬∃ L : Submodule ℝ (Mat K m), BracketClosed L ∧
      (∀ Q ∈ L, PoMoSupport Q) ∧
      generator r d₁ μ₁ ∈ L ∧ generator r d₂ μ₂ ∈ L := by
  exact PoMoLie.no_lie_extension hm r d₁ d₂ μ₁ μ₂ e hr hμ

theorem lie_model_is_scalar {K m : ℕ} (hm : 1 ≤ m)
    (r : Fin (m + 1) → ℝ) (hfirst : r 0 ≠ 0) (hlast : r ⟨m, by omega⟩ ≠ 0)
    (L : Submodule ℝ (Mat K m)) (hc : BracketClosed L)
    (hs : ∀ Q ∈ L, Q ∈ PoMoSpace r)
    (d₀ : ℝ) (μ₀ : MutationRates K) (hd : d₀ ≠ 0)
    (h₀ : generator r d₀ μ₀ ∈ L) :
    ∀ Q ∈ L, ∃ c : ℝ, Q = c • generator r d₀ μ₀ := by
  exact PoMoLie.lie_model_is_scalar hm r hfirst hlast L hc hs d₀ μ₀ hd h₀

end PoMoLieChallenge
