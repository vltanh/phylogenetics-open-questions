module

public import FullTreeClosure.OrderDefs

set_option autoImplicit false

@[expose] public section

namespace FullTreeClosureDraft
open Finset Relation

universe u

structure Diagram (X V : Type*) where
  edge : V → V → Prop
  rank : V → ℕ
  down : ∀ {u v}, edge u v → rank v < rank u
  leaf : X → V
  labels : Function.Injective leaf
  sinks : ∀ v, (¬ ∃ w, edge v w) ↔ ∃ x, leaf x = v

namespace Diagram
variable {X V : Type*} (G : Diagram X V)

abbrev Reach := ReflTransGen G.edge

def Common (p : Label X) (v : V) := ∀ x ∈ p.val, G.Reach v (G.leaf x)

def Least (p : Label X) (v : V) := G.Common p v ∧ ∀ u, G.Common p u → G.Reach u v

def Minimal (p : Label X) (v : V) :=
  G.Common p v ∧ ∀ u, G.Common p u → G.Reach v u → u = v

def full (p q : Label X) := ∃ u v, G.Least p u ∧ G.Least q v ∧ G.Reach v u

def Realizes [DecidableEq X] (A : Finset (Comparison X)) :=
  (∀ p, Supported A p → ∃ v, G.Least p v) ∧ Faithful G.full A

def Rooted := ∃ r, ∀ v, G.Reach r v

def NoUnary := ∀ u v, G.edge u v → ∃ w, G.edge u w ∧ w ≠ v

def Shallow := ∀ u v w z, G.edge u v → G.edge v w → ¬ G.edge w z

end Diagram

variable {X : Type u} [DecidableEq X]

def Realizable (A : Finset (Comparison X)) :=
  ∃ (V : Type u) (_ : Finite V) (G : Diagram X V), G.Realizes A

def ClassicalClosure (A : Finset (Comparison X)) (p q : Label X) :=
  ∀ (V : Type u) (_ : Finite V) (G : Diagram X V), G.Realizes A → G.full p q

def Represents (F : OrderOf X) (A : Finset (Comparison X)) :=
  Restricted F A ∧ Realizable A ∧ ∀ p q, ClassicalClosure A p q ↔ F p q

def Minimum (F : OrderOf X) (n : ℕ) :=
  (∀ A, Represents F A → n ≤ A.card) ∧ ∃ A, Represents F A ∧ A.card = n

def NetworkOrder (F : OrderOf X) :=
  ∃ (V : Type u) (_ : Finite V) (G : Diagram X V), G.Rooted ∧ G.NoUnary ∧ G.full = F

def ShallowOrder (F : OrderOf X) :=
  ∃ (V : Type u) (_ : Finite V) (G : Diagram X V),
    G.Rooted ∧ G.NoUnary ∧ G.Shallow ∧ G.full = F

def Layered [Fintype X] (P : Profile X) :=
  ∀ p q, P.used p → P.used q → 2 ≤ (P.span p).card → P.span q ≠ univ →
    ¬ P.span p ⊂ P.span q

end FullTreeClosureDraft
