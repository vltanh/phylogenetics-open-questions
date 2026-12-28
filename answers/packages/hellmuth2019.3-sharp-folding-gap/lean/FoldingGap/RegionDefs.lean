module

public import FoldingGap.MultiDefs

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

variable {V S : Type}

/-- A union of components away from the root when r is removed. -/
structure Region (N : Graph V S) (r : V) (U : V → Prop) : Prop where
  root : ¬U N.root
  omitPoint : ¬U r
  closed : ∀ x y, Arc N x y → x ≠ r → y ≠ r → (U x ↔ U y)

/-- A pair that cannot be isolated from any other species by a vertex cut. -/
def Locked (N : Graph V S) (a b : S) :=
  ∀ r U, Region N r U → U (N.leaf a) → U (N.leaf b) → ∀ c, U (N.leaf c)

def Boundary (N : Graph V S) (v : V) :=
  ∃ a b c, Locked N a b ∧ ∃ z F, Side N z F ∧
    F (N.leaf a) ∧ F (N.leaf b) ∧ ¬ F (N.leaf c) ∧
    v ≠ z ∧ ∃ u, Arc N u v ∧ ¬(F u ↔ F v)

structure Anchored (N : Graph V S) (j z : V) (F : V → Prop) : Prop extends Side N z F where
  fixed : ∀ u v, Arc N u v → v ≠ z → v ≠ j → (F u ↔ F v)

/-- Each request (a,b,c) requires both ab|c and bc|a. -/
def RealizesConflicts (N : Graph V S) (R : S → S → S → Prop) :=
  ∀ a b c, R a b c → Shows N a b c ∧ Shows N b c a

def ClosedOn (R : S → S → S → Prop) (U : S → Prop) :=
  ∀ a b c, R a b c → (U a ∧ U b → U c) ∧ (U b ∧ U c → U a) ∧ (U a ∧ U c → U b)

def Spans (R : S → S → S → Prop) := ∀ U, ClosedOn R U → ∀ a b c, R a b c →
  (U a ∧ U b ∨ U b ∧ U c) → ∀ x, U x

def ExactOne (R : S → S → S → Prop) :=
  ∃ X : S → ℕ, (∀ a, X a ≤ 1) ∧ ∀ a b c, R a b c → X a + X b + X c = 1

end FoldingGap
