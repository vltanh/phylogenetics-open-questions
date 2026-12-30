module

public import DistanceMoments.Decision
public import DistanceMoments.Sensor
public import DistanceMoments.Inference

set_option autoImplicit false

@[expose] public section

namespace DistanceMoments
noncomputable section
open Finset

def Cactus.Concordant {X V E H V' E' J : Type} [Fintype H] [DecidableEq E]
    (N : Cactus X V E H) (M : Cactus X V' E' J)
    (L : E → ℝ) (R : E' → ℝ) (p : H → ℝ) (q : J → ℝ) :=
  ∃ (φ : V ≃ V') (ρ : E ≃ E') (ι : H ≃ J),
    (∀ α, φ (N.leaf α) = M.leaf α) ∧
    (∀ e x y, N.joins e x y ↔ M.joins (ρ e) (φ x) (φ y)) ∧
    (∀ h e, e ∈ N.cycle h ↔ ρ e ∈ M.cycle (ι h)) ∧
    (∀ h, φ (N.hybrid h) = M.hybrid (ι h)) ∧
    (∀ h, ρ (N.bridge h) = M.bridge (ι h)) ∧
    (∀ h, ((∀ u, ρ (N.incoming h u) = M.incoming (ι h) u) ∧ p h = q (ι h)) ∨
      ((∀ u, ρ (N.incoming h u) = M.incoming (ι h) (!u)) ∧ p h = 1 - q (ι h))) ∧
    ∃ t : H → ℝ, ∀ e, R (ρ e) = L e + N.Transfer t e

end
end DistanceMoments
