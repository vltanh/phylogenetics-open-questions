module

public import SequenceML.Network

set_option autoImplicit false

@[expose] public section

namespace SequenceML
noncomputable section
open Finset
open scoped Classical

variable {n s v : ℕ} {P : Type}


abbrev Mode (n : ℕ) := Block n →₀ ℕ

def profile (r : Alignment n s) : Mode n :=
  Finsupp.equivFunOnFinite.symm (degree r)

def column (r : Alignment n s) (j : Fin s) := fun i => r i j

def unitMode (a : Fin n → Base) : Mode n :=
  Finsupp.equivFunOnFinite.symm (fun b => if ∑ i, b i • a i = 0 then 0 else 1)

def unitWeight (x a : Fin n → Base) : ℚ :=
  if ∑ i, a i = 0 then (∏ i, sign (a i) (x i)) / (4:ℚ)^n else 0

def columnPoly (x : Fin n → Base) : Poly (Block n) :=
  ∑ a, MvPolynomial.monomial (unitMode a) (unitWeight x a)

def profiles (o : Alignment n s) : Poly (Block n) :=
  ∏ j, columnPoly (column o j)

abbrev Channel (n : ℕ) := {b : Block n // b ≠ 0}

def representatives (n s : ℕ) (m : Mode n) : Alignment n s :=
  if h : ∃ r : Alignment n s, profile r = m then Classical.choose h else 0

def unitTable (d : Design v P) (r : Alignment n s) (H : State n v) : Poly P :=
  let F := H (Fin.last v)
  MvPolynomial.C (rootFactor d.root r F.length F)

def response (N : Network v) (d : Design v P) (atNode : Fin n → Vertex v)
    (r : Alignment n s) : Poly P :=
  (schedule v).foldr (stepPoly N d) (unitTable d) r (initial atNode)

def compressed (N : Network v) (d : Design v P)
    (atNode : Fin n → Vertex v) (o : Alignment n s) : Poly P :=
  ∑ m ∈ (profiles o).support, MvPolynomial.C ((profiles o).coeff m) *
    response N d atNode (representatives n s m)

end
end SequenceML
