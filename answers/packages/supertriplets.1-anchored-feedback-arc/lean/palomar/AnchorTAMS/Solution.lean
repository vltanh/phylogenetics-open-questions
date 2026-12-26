import AnchorTAMS.Main

namespace AnchorTAMSChallenge
open AnchorTAMS

theorem rounding {n : ℕ} {ι : Type*} [Fintype ι]
    (s t : ι → Fin n) (w : ι → ℕ) (d : Fin n → ℕ) (c : ι → ℕ)
    (hne : ∀ i, s i ≠ t i) (hv : Valid s t w d c) :
    ∃ r : Fin n → ℕ, Function.Injective r ∧
      2 * backward s t w r ≤ ∑ i, c i := by
  exact AnchorTAMS.rounding s t w d c hne hv

theorem threshold_iff {n : ℕ} {ι : Type*} [Fintype ι]
    (s t : ι → Fin n) (w : ι → ℕ) (hne : ∀ i, s i ≠ t i) (K : ℕ) :
    (∃ (d : Fin n → ℕ) (c : ι → ℕ), Valid s t w d c ∧ (∑ i, c i) ≤ K) ↔
    (∃ r : Fin n → ℕ, Function.Injective r ∧ 2 * backward s t w r ≤ K) := by
  exact AnchorTAMS.threshold_iff s t w hne K

end AnchorTAMSChallenge
