module

public import SequenceML.Process

set_option autoImplicit false

@[expose] public section

namespace SequenceML
noncomputable section
open Finset
open scoped Classical

variable {n s : ℕ} {P : Type}


abbrev Spectrum (P : Type) := List (ℕ × Poly P)

def value (x : P → ℝ) (m : Spectrum P) (z : ℝ) : ℝ :=
  (m.map fun a => evaluate x a.2 * z^a.1).sum

def through (m : Spectrum P) (i : P) : Poly P :=
  (m.map fun a => a.2 * MvPolynomial.X i ^ a.1).sum

def below (a : ℕ) (m : Spectrum P) := ∀ p ∈ m, p.1 ≤ a

def liftTerms (D A : ℕ) (m : Spectrum P) : Spectrum P :=
  m.flatMap fun p =>
    let q := MvPolynomial.C ((D:ℚ) / (A - (p.1:ℚ))) * p.2
    [(p.1,q),(A,-q)]

def expandEdge (c : Clock) (r : Alignment n s) (B : Forest n → Poly P) :
    ℕ → Forest n → Spectrum P
  | 0,F => [(hazard c r F, B F)]
  | k+1,F => (hazard c r F, B F) ::
    (mergers F).flatMap fun G => liftTerms c.D (hazard c r F) (expandEdge c r B k G)

def rootFactor (c : Clock) (r : Alignment n s) : ℕ → Forest n → ℚ
  | 0, _ => 1
  | k+1, F => if count F = 0 then 1 else
    ((mergers F).map fun G => ((c.D:ℚ) / hazard c r F) * rootFactor c r k G).sum

def Represents (x : P → ℝ) (V : Trace n → ℝ) (B : Alignment n s → Poly P) :=
  ∀ tr, V tr = ∑ r, evaluate x (B r) * moment r tr

end
end SequenceML
