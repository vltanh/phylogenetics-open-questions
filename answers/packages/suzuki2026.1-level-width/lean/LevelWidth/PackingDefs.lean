module

public import LevelWidth.Defs

set_option autoImplicit false

@[expose] public section

namespace LevelWidth

variable {V J B : Type}

/-- A simple path, storing its vertex set. -/
inductive Thread (E : V → V → Prop) : V → V → Set V → Prop where
  | tip (a : V) : Thread E a a {a}
  | step {a b c : V} {T : Set V} (arc : E a b)
      (rest : Thread E b c T) (fresh : a ∉ T) : Thread E a c (insert a T)

/-- Constancy of a binary colouring on the surviving edges of a set. -/
def Respects (E : V → V → Prop) (U : Set V) (z : Option V) (paint : V → Bool) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, some x ≠ z → some y ≠ z → E x y → paint x = paint y

/-- Cut criterion for an induced connected subgraph without a cut vertex. -/
def Solid (E : V → V → Prop) (U : Set V) : Prop :=
  ∀ z : Option V, ∀ paint : V → Bool, Respects E U z paint →
    ∀ x ∈ U, ∀ y ∈ U, some x ≠ z → some y ≠ z → paint x = paint y

structure View (V : Type) where
  edge : V → V → Prop
  retic : V → Prop

def AtMost (G : View V) (k : ℕ) : Prop :=
  ∀ U : Set V, Solid G.edge U → Nat.card {v : V // G.retic v ∧ v ∈ U} ≤ k

/-- One unit token for each unit of item weight. -/
abbrev Token (weight : J → ℕ) := Σ j, Fin (weight j)

def Fits (weight : J → ℕ) (assignment : J → B) (k : ℕ) : Prop :=
  ∀ b, Nat.card {t : Token weight // assignment t.1 = b} ≤ k

/-- The reticulation at each token lies on a cycle containing the designated bin edge. -/
structure Routing (G : View V) (weight : J → ℕ) (assignment : J → B) where
  mark : Token weight ↪ V
  retic : ∀ t, G.retic (mark t)
  src : B → V
  dst : B → V
  distinct : ∀ b, src b ≠ dst b
  rail : ∀ b, G.edge (src b) (dst b)
  route : ∀ t, ∃ U : Set V, mark t ∈ U ∧
    Thread G.edge (src (assignment t.1)) (dst (assignment t.1)) U

/-- A lifted assignment has exactly its token reticulations, separated across bins. -/
structure Lift (G : View V) (weight : J → ℕ) (assignment : J → B) where
  mark : Token weight ↪ V
  exactRetics : ∀ v, G.retic v ↔ ∃ t, mark t = v
  separate : ∀ t u, assignment t.1 ≠ assignment u.1 →
    ∃ z : Option V, ∃ paint : V → Bool, Respects G.edge Set.univ z paint ∧
      some (mark t) ≠ z ∧ some (mark u) ≠ z ∧ paint (mark t) ≠ paint (mark u)

end LevelWidth
