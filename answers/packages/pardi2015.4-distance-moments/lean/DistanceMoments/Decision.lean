module

public import DistanceMoments.Defs

set_option autoImplicit false

@[expose] public section

namespace DistanceMoments
noncomputable section
open Finset

variable {X : Type}

def determinant (m : ContrastMoments X) := m.v * (m.q - m.v^2) - m.t^2

def passes (τ : ℝ) (m : ContrastMoments X) := τ < m.v ∧ |determinant m| ≤ τ

def linked (τ : ℝ) (Q : Quartet X) (m : ContrastMoments X) := τ < |Q.eval m.g|

end
end DistanceMoments
