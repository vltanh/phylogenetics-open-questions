module

public import CriticalCensus.Forest

@[expose] public noncomputable section

namespace CriticalCensus

theorem moment_decay {q b : ℕ} {M : Channel q} {A α : ℝ}
    (hb : 2 ≤ b) (hM : Stochastic M) (ha : 0 < A) (hp : 0 < α) (hl : α < 1) :
    ∃ E : ℝ, 0 < E ∧ ∀ u : ℕ → Vec q, (∀ i, u 0 i ≤ 1) →
      (∀ n i, (b:ℝ) * u (n+1) i ≤ (∑ j, M i j * u n j) + b * (A * α^(n+1))^2) →
      ∀ n i, u n i ≤ (E / ((n:ℝ)+1)^3)^2 := by
  sorry

end CriticalCensus
