module

public import CriticalCensus.Forest

@[expose] public noncomputable section

namespace CriticalCensus

open scoped Classical

theorem survival_zero {q : ℕ} (b : ℕ) (M : Channel q) (R : Set (Fin q)) (i : Fin q) :
    survival b M R 0 i = if i ∈ R then 0 else 1 := by
  sorry

theorem survival_step {q : ℕ} {b : ℕ} {M : Channel q} (hM : Stochastic M)
    (R : Set (Fin q)) (n : ℕ) (i : Fin q) :
    survival b M R (n+1) i =
      1 - (1 - ∑ j, M i j * survival b M R n j)^b := by
  sorry

theorem survival_closed {q : ℕ} {b : ℕ} {M : Channel q} {R : Set (Fin q)}
    (hM : Stochastic M) (hR : Closed M R) (n : ℕ) {i : Fin q} (hi : i ∈ R) :
    survival b M R n i = 0 := by
  sorry

end CriticalCensus
