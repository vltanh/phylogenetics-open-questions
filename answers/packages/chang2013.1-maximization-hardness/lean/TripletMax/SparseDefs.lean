module

public import TripletMax.PathDefs
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Union

@[expose] public section

namespace TripletMax

open Finset

/-- Last positive-price state before the destination. The recursion
parameter can be the width of the interval. -/
def avoid (H : Finset Clade) : ℕ → Clade → Clade → ℕ
  | 0, A, B => ways A B
  | n+1, A, B =>
      ways A B - ∑ C ∈ between H A B, ways A C * avoid H n C B

def clearRun (H : Finset Clade) (B A : Clade) : ℕ :=
  avoid H (A.card - B.card) B A

def pairStates (p : Clade × Clade) : Finset Clade :=
  {p.1 ∪ p.2, p.1 ∩ p.2, (p.1 ∪ p.2) \ (p.1 ∩ p.2)}

def states (X : Clade) (H : Finset Clade) : Finset Clade :=
  insert X (X.image (fun x => {x}) ∪ H ∪ (H ×ˢ H).biUnion pairStates)

/-- A singleton, a path that pays only its destination, or a split
into two represented subproblems. -/
def offers (w : Price) (H V : Finset Clade) (f : Price) (A : Clade) : Finset ℕ :=
  (if A.card = 1 then {0} else ∅) ∪
  ((V.filter fun B => B.Nonempty ∧ B ⊂ A ∧ 0 < clearRun H B A).image
    fun B => f B + w A) ∪
  ((V.filter fun B => B.Nonempty ∧ B ⊂ A ∧ A \ B ∈ V).image
    fun B => f B + f (A \ B) + w A)

def minimum (s : Finset ℕ) : ℕ := if h : s.Nonempty then s.min' h else 0

def costs (w : Price) (H V : Finset Clade) : ℕ → Price
  | 0 => fun _ => 0
  | n+1 => fun A => if A.card = n+1 then
      minimum (offers w H V (costs w H V n) A) else costs w H V n A

def ExactTable (w : Price) (X : Clade) (H V : Finset Clade) (f : Price) : Prop :=
  ∀ A ∈ V, A.Nonempty → A ⊆ X →
    f A ∈ offers w H V f A ∧ ∀ v ∈ offers w H V f A, f A ≤ v

/-- A represented state or an unfinished zero-price run from one. -/
def Anchor (w : Price) (V : Finset Clade) (f : Price) (t : Tree) : Prop :=
  ∃ B ∈ V, B.Nonempty ∧ B ⊆ leaves t ∧ 0 < safe w B (leaves t) ∧
    f B ≤ price w t ∧ (leaves t ∈ V → B = leaves t)

def bestRF (P : Family) (X : Clade) : ℕ :=
  2 * P.length * (X.card - 1) -
    2 * costs (freq P) (support P) (states X (support P)) X.card X

end TripletMax
