module

public import CriticalCensus.Forest

@[expose] public noncomputable section

namespace CriticalCensus

def reachableList {q : ℕ} (b : ℕ) (M : Channel q) (n : ℕ) (x y : Level q) : Prop :=
  0 < forest b M n x (fun t => if t = y then 1 else 0)

theorem positive_forest {q : ℕ} {M : Channel q} (hM : Stochastic M) (b n : ℕ)
    (x : Level q) (f : Level q → ℝ) (hf : ∀ t, 0 ≤ f t) :
    0 < forest b M n x f ↔ ∃ y, reachableList b M n x y ∧ 0 < f y := by
  sorry

theorem reach_cut {q : ℕ} {M : Channel q} (hM : Stochastic M) (b n k : ℕ)
    (x y : Level q) :
    reachableList b M (n+k) x y ↔
      ∃ z, reachableList b M n x z ∧ reachableList b M k z y := by
  sorry

theorem reach_append {q : ℕ} {M : Channel q} (hM : Stochastic M) (b n : ℕ)
    (x y z : Level q) :
    reachableList b M n (x++y) z ↔
      ∃ u v, reachableList b M n x u ∧ reachableList b M n y v ∧ z = u++v := by
  sorry

end CriticalCensus
