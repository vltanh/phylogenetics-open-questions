module

public import HammingPartitions.Decision

@[expose] public noncomputable section

namespace HammingPartitions

theorem anchor_simulation {n k r : ℕ} (p : Alignment n k r → ℝ)
    (hp : orbitInvariant p) (i : Fin n) (z : Word k r) (y : Alignment n k r) :
    mass p (fun x => anchorChange i z x = y) =
      if y i = z then (r : ℝ) ^ k * p y else 0 := by
  sorry

end HammingPartitions
