import Mathlib

open scoped BigOperators
namespace ThreeCenter

def bonus (w : ℤ) : ℤ := max (w - 1) 0
def chosen (x : Bool) : ℤ := if x then 1 else 0
def loss (w : ℤ) (x : Bool) : ℤ := if x then 3 - w else 0
def slack (w : ℤ) (x : Bool) : ℤ :=
  if x then (if w = 0 then 1 else 0) else bonus w

-- Rank certificates exclude directed cycles. On finite V these degree
-- conditions characterize a spanning directed path from s to t.
structure DirectedPath {V : Type*} (s t : V) (R : V → V → Prop) : Prop where
  noIn : ∀ u, ¬ R u s
  noOut : ∀ v, ¬ R t v
  next : ∀ u, u ≠ t → ∃ v, R u v
  prev : ∀ v, v ≠ s → ∃ u, R u v
  rightUnique : ∀ u v w, R u v → R u w → v = w
  leftUnique : ∀ u v w, R u w → R v w → u = v
  ranked : ∃ r : V → ℕ, ∃ b : ℕ, (∀ u, r u < b) ∧ ∀ u v, R u v → r u < r v

def bridge {V : Type*} (s t : V) (a b : Fin 3 × V) : Prop :=
  (a = (0,t) ∧ b = (1,s)) ∨ (a = (1,t) ∧ b = (2,s))

def glue {V : Type*} (s t : V) (R : V → V → Prop) (a b : Fin 3 × V) : Prop :=
  (a.1 = b.1 ∧ R a.2 b.2) ∨ bridge s t a b

def SaturatedPath {V : Type*} (s t : V) (R M : V → V → Prop) : Prop :=
  ∃ P : V → V → Prop, DirectedPath s t P ∧
    (∀ u v, P u v → R u v) ∧ (∀ u v, M u v → P u v)

end ThreeCenter
