module

public import BinaryPLR.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic

@[expose] public section

namespace BinaryPLR

variable {R : Type*} [AddCommMonoid R]

/-- Natural coefficients implemented by repeated addition. -/
def repeatAdd : Nat → R → R
  | 0, _ => 0
  | n + 1, x => repeatAdd n x + x

/-- The same linear combination as PLR, with arbitrary independent weights.
For real weights it is `u * totalPath + v * totalLabel`. -/
def weighted (u v : R) (σ : Nat → Path) (a b : Tree) : R :=
  repeatAdd (totalPath σ a b) u + repeatAdd (totalLabel a b) v

end BinaryPLR
