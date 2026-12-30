module

public import RobustOrientations.Defs
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Relation
public import Mathlib.Data.Set.Function
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace RobustOrientations

def Step (b : Bool) (x y : ℚ) : Prop := if b then y < x else x < y

variable {V E : Type} (G : Graph V E) (n : ℕ)

/-- A replacement path constrains its endpoints only when every edge has the same direction. -/
def Constraints (b : SubEdge E n → Bool) (r : V → ℚ) : Prop :=
  ∀ e, ((∀ i : Fin (n + 1), b (e, i) = false) → r (G.left e) < r (G.right e)) ∧
    ((∀ i : Fin (n + 1), b (e, i) = true) → r (G.right e) < r (G.left e))

def OtherArc (d : E → Bool) (e : E) (x y : V) : Prop :=
  ∃ f, f ≠ e ∧ G.tail d f = x ∧ G.head d f = y

def Nontransitive (d : E → Bool) : Prop :=
  ∀ e, ¬Relation.TransGen (OtherArc G d e) (G.tail d e) (G.head d e)

def OmitRank (d : E → Bool) (e : E) : Prop :=
  ∃ r : V → ℚ, ∀ f, f ≠ e → r (G.tail d f) < r (G.head d f)

def Spare [DecidableEq E] (d : E → Bool) (k : ℕ) : Prop :=
  ∀ A : Finset E, A.card = k → ∀ e ∉ A, OmitRank G (flip d A) e

def Graph.Bipartite : Prop := ∃ c : V → Bool, ∀ e, c (G.left e) ≠ c (G.right e)

def Graph.degree [Fintype E] [DecidableEq V] (v : V) : ℕ :=
  (Finset.univ.filter (fun e => G.left e = v ∨ G.right e = v)).card

end RobustOrientations
