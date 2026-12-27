module

public import FullTreeClosure.Model

set_option autoImplicit false

@[expose] public section

namespace FullTreeClosureDraft
open Finset Relation

universe u

variable {X : Type u} [DecidableEq X]

structure Profile (X : Type*) [DecidableEq X] where
  used : Label X → Prop
  span : Label X → Finset X
  leaves : ∀ x, used (diagonal x)
  fixed : ∀ x, span (diagonal x) = {x}
  ends : ∀ p, used p → p.val ⊆ span p
  closed : ∀ p q, used p → used q → p.val ⊆ span q → span p ⊆ span q

abbrev OrderOf (X : Type*) := Label X → Label X → Prop

def Profile.rel (P : Profile X) (p q : Label X) : Prop :=
  P.used p ∧ P.used q ∧ p.val ⊆ P.span q

def Same (F : OrderOf X) (A : Finset (Comparison X)) : Prop :=
  ∀ p q, Plus A p q ↔ F p q

def Faithful (F : OrderOf X) (A : Finset (Comparison X)) : Prop :=
  ∀ p q, Raw A p q → F p q ∧ (ReflTransGen (Raw A) q p ↔ F q p)

def Restricted (F : OrderOf X) (A : Finset (Comparison X)) : Prop :=
  ∀ p q, Raw A p q → F p q

def Generates (F : OrderOf X) (A : Finset (Comparison X)) : Prop :=
  Faithful F A ∧ Same F A

def Optimum (F : OrderOf X) (n : ℕ) : Prop :=
  (∀ A, Same F A → n ≤ A.card) ∧ ∃ A, Generates F A ∧ A.card = n

def FullMasks (P : Profile X) (A : Finset (Comparison X)) : Prop :=
  ∀ q, P.used q → ∀ x ∈ P.span q, Seen (Plus A) x q

noncomputable def predecessorSet [Fintype X] (A : Finset (Comparison X)) (q : Label X) :
    Finset X := by
  classical
  exact univ.filter fun x => Seen (Plus A) x q

end FullTreeClosureDraft
