module

public import Bicomb.Restriction

@[expose] public noncomputable section

namespace Bicomb

open scoped Classical

/-- A description by two lists in bottom-first order. An arm can be empty. -/
def Represents (x : Labels) (h : Hierarchy) (l r : List ℕ) : Prop :=
  l.Nodup ∧ r.Nodup ∧ Disjoint l.toFinset r.toFinset ∧
    l.toFinset ∪ r.toFinset = x ∧ arms l r = h

/-- Count root children of size i when both children are nonsingletons. -/
def sides (i : ℕ) (x : Labels) (h : Hierarchy) : ℝ :=
  ((h.filter fun a => (x \ a) ∈ h ∧ 2 ≤ a.card ∧ 2 ≤ (x \ a).card ∧ a.card = i).card : ℝ)

def sideMass (p : Law) (x : Labels) (i : ℕ) : ℝ :=
  expect p x (sides i x)

end Bicomb
