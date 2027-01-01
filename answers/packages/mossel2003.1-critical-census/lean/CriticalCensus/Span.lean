module

public import CriticalCensus.Reach

@[expose] public noncomputable section

namespace CriticalCensus

def projected {d : ℕ} (xs : Level (d+1)) : Fin d → ℤ :=
  fun i => counts xs i.castSucc

def blockSet {d : ℕ} (b : ℕ) (M : Channel (d+1)) (L : ℕ) : Set (Fin d → ℤ) :=
  {s | ∃ i y, reachableList b M L [i] y ∧ s = projected y}

theorem span_inclusion {d b L n : ℕ} {M : Channel (d+1)} (hM : Stochastic M)
    (hn : L ≤ n) {x y : Level (d+1)} (hy : reachableList b M n x y) :
    projected y ∈ AddSubgroup.closure (blockSet b M L) := by
  sorry

end CriticalCensus
