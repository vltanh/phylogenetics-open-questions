module

public import FullTreeClosure.NetworkDefs

set_option autoImplicit false

@[expose] public section

namespace FullTreeClosureDraft
open Finset Relation


namespace Diagram
variable {X V : Type*} (G : Diagram X V)

def Tree := G.Rooted ∧ ∀ a b c, G.edge a c → G.edge b c → a = b

variable [Fintype X] [DecidableEq X]

noncomputable def below (v : V) : Finset X := by
  classical
  exact univ.filter fun x => G.Reach v (G.leaf x)

noncomputable def clusters : Finset (Finset X) := by
  classical
  exact univ.filter fun c => ∃ v, c = G.below v

end Diagram

variable {X : Type*} [Fintype X] [DecidableEq X]

noncomputable def maskOf (F : OrderOf X) (p : Label X) : Finset X := by
  classical
  exact univ.filter fun x => F (diagonal x) p

def Coherent (F : OrderOf X) :=
  (∀ x, F (diagonal x) (diagonal x)) ∧
  (∀ x, maskOf F (diagonal x) = {x}) ∧
  (∀ p q, F p q ↔ F p p ∧ F q q ∧ p.val ⊆ maskOf F q) ∧
  (∀ p q, F p q → maskOf F p ⊆ maskOf F q)

end FullTreeClosureDraft
