module
public import RMNetwork.Model
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RMNetwork
open Finset Filter
open scoped Classical

/-- The active part of a network during reconstruction. -/
structure Arbor (X V : Type) where
  live : V → Prop
  used : X → Prop
  root : V
  tip : X → V
  edge : V → V → Prop
  rank : V → ℕ

namespace Arbor

variable {X V W : Type} {A : Arbor X V} {B : Arbor X W} {u v w a b : V} {x y z : X}

def Stem (A : Arbor X V) (u v : V) : Prop :=
  A.edge u v ∧ ∀ a, A.edge a v → a = u

def Merge (A : Arbor X V) (a b v : V) : Prop :=
  a ≠ b ∧ ∀ w, A.edge w v ↔ w = a ∨ w = b

def Fork (A : Arbor X V) (u v w : V) : Prop :=
  v ≠ w ∧ ∀ a, A.edge u a ↔ a = v ∨ a = w

def Base (A : Arbor X V) (v : V) : Prop :=
  v = A.root ∨ ∃ a, A.Stem a v

def Leaf (A : Arbor X V) (v : V) : Prop :=
  A.Base v ∧ (∃ x, A.used x ∧ A.tip x = v) ∧ ∀ a, ¬A.edge v a

def Split (A : Arbor X V) (v : V) : Prop :=
  A.Base v ∧ ∃ a b, A.Fork v a b ∧ A.Stem v a

def Join (A : Arbor X V) (v : V) : Prop :=
  (∃ a b, A.Merge a b v) ∧ ∃ c, A.Stem v c ∧ ∀ d, A.edge v d → d = c

structure Sound (A : Arbor X V) : Prop where
  root : A.live A.root
  source : ∀ v, ¬A.edge v A.root
  closed : ∀ {u v}, A.edge u v → A.live u ∧ A.live v
  order : ∀ {u v}, A.edge u v → A.rank u < A.rank v
  child : ∀ {v}, A.edge A.root v → A.Stem A.root v
  tips : ∀ {x}, A.used x → A.live (A.tip x) ∧ A.Leaf (A.tip x)
  inj : ∀ {x y}, A.used x → A.used y → A.tip x = A.tip y → x = y
  shape : ∀ {v}, A.live v → A.Leaf v ∨ A.Split v ∨ A.Join v

/-- A choice of one incoming edge at each nonroot live vertex. -/
def Pick (A : Arbor X V) (P : V → V) : Prop :=
  ∀ v, A.live v → v ≠ A.root → A.edge (P v) v

def Pair (A : Arbor X V) (x y : X) : Prop := A.used x ∧ A.used y ∧ x ≠ y

def Cherry (A : Arbor X V) (x y : X) (u : V) : Prop :=
  A.Pair x y ∧ A.Fork u (A.tip x) (A.tip y)

def Hybrid (A : Arbor X V) (x y : X) (u v : V) : Prop :=
  A.Pair x y ∧ A.Fork u (A.tip x) v ∧ (∃ a, A.Merge u a v) ∧ A.edge v (A.tip y)

def Match (A : Arbor X V) (B : Arbor X W) : Prop :=
  ∃ f : V → W, Set.BijOn f {v | A.live v} {v | B.live v} ∧
    (∀ x, A.used x → f (A.tip x) = B.tip x) ∧
    ∀ u v, A.live u → A.live v → (A.edge u v ↔ B.edge (f u) (f v))

end Arbor
end RMNetwork
