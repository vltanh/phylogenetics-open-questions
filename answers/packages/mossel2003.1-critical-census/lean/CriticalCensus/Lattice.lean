module

public import CriticalCensus.Homogeneous
public import CriticalCensus.Span

@[expose] public noncomputable section

namespace CriticalCensus

theorem common_lattice {d b L : ℕ} {M : Channel (d+1)}
    (hb : 2 ≤ b) (hM : Stochastic M) (hpow : ∀ i j, 0 < (M ^ L) i j) :
    (0 : Fin d → ℤ) ∈ blockSet b M L ∧
    (∀ a : Fin d, (fun k => if k = a then (b:ℤ)^L else 0) ∈ blockSet b M L) ∧
    ∀ n ≥ 2*L, ∀ i : Fin (d+1),
      blockSet b M L ⊆ {s | ∃ y, reachableList b M n [i] y ∧ s = projected y} ∧
      {s | ∃ y, reachableList b M n [i] y ∧ s = projected y} ⊆
        (AddSubgroup.closure (blockSet b M L) : Set (Fin d → ℤ)) := by
  sorry

end CriticalCensus
