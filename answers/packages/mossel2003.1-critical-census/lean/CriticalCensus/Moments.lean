module

public import CriticalCensus.Forest

@[expose] public noncomputable section

namespace CriticalCensus

theorem branch_moments {q b : ℕ} {M : Channel q} (hM : Stochastic M) (hb : 2 ≤ b)
    (a : Fin q) (z : ℝ) (n : ℕ) (i : Fin q) :
    forest b M n [i] (share b n a) = (M ^ n) i a ∧
    (b:ℝ) * moment b M a z (n+1) i =
      (∑ j, M i j * moment b M a z n j) +
      ((b:ℝ)-1) * ((M ^ (n+1)) i a - z)^2 := by
  sorry

end CriticalCensus
