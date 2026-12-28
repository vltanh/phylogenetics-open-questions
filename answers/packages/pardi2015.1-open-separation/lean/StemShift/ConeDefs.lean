module

public import StemShift.Defs

@[expose] public noncomputable section
namespace StemShift
open scoped Classical

/-- The possible edge lengths in a cone with branching vertices a, t, u.
A and B leave a, J joins t to u. X,Y leave t and U,V leave u. -/
structure Cone where
  A : Finset ℝ
  B : Finset ℝ
  J : Finset ℝ
  X : Finset ℝ
  Y : Finset ℝ
  U : Finset ℝ
  V : Finset ℝ
  a : A.Nonempty
  b : B.Nonempty
  x : X.Nonempty
  u : U.Nonempty
  v : V.Nonempty
  ha : ∀ a ∈ A, 0 < a
  hb : ∀ b ∈ B, 0 < b

def via (A L : Finset ℝ) (p : ℝ) : Prop :=
  ∃ a ∈ A, ∃ x ∈ L, p = a+x

namespace Cone

def arm (G : Cone) (p : ℝ) : Prop := p ∈ G.X ∨ via G.J G.U p

/-- Only the indicated consequences of distinct path lengths are used. -/
def separated (G : Cone) : Prop :=
  (∀ p, via G.B G.U p → ¬ via G.A G.X p) ∧
  (∀ q, via G.B G.V q → ¬ via G.A G.Y q) ∧
  (∀ a ∈ G.A, ∀ b ∈ G.A, ∀ p q, G.arm p → G.arm q → a+p = b+q → a = b)

def atRoot (G : Cone) (p q : ℝ) : Prop :=
  (via G.A G.X p ∧ via G.B G.V q) ∨ (via G.B G.U p ∧ via G.A G.Y q)

def atFirst (G : Cone) (p q : ℝ) : Prop :=
  (p ∈ G.X ∧ q ∈ G.Y) ∨ (p ∈ G.X ∧ via G.J G.V q) ∨
    (via G.J G.U p ∧ q ∈ G.Y)

def row (G : Cone) (p q : ℝ) : Set ℝ :=
  {h | (h = 0 ∧ G.atRoot p q) ∨
       (h ∈ G.A ∧ G.atFirst p q) ∨
       ((h ∈ G.B ∨ via G.A G.J h) ∧ p ∈ G.U ∧ q ∈ G.V)}

def table (G : Cone) (k : ℝ × ℝ) : Set ℝ := G.row k.1 k.2

end Cone

end StemShift
