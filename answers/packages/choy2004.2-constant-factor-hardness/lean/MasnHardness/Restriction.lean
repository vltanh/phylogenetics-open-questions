module

public import MasnHardness.Network

set_option autoImplicit false

@[expose] public section

namespace MasnHardnessChallenge
noncomputable section
open Finset
open scoped Classical

variable {V W α β : Type} [DecidableEq V] [DecidableEq W]
  {N : Network V α} {P : Network W β} {u v w : V}
  {A B C : Set V} {a b : α}
variable {S D : Finset V} {K : Finset α}

def live (N : Network V α) (K : Finset α) := N.vertices.filter fun v =>
  ∃ y a, a ∈ K ∧ N.label y = some a ∧ Reach N v y

/-- Direct arcs and paths that skip only vertices outside the retained set. -/
inductive Link (N : Network V α) (S : Finset V) : V → V → Prop
  | edge {x y : V} : Edge N x y → Link N S x y
  | join {x y z : V} : y ∉ S → Link N S x y → Link N S y z → Link N S x z

def Contractible (N : Network V α) (S : Finset V) (x : V) :=
  x ∈ S ∧ (∃ y ∈ S, Link N S x y) ∧
  (∀ y ∈ S, ∀ z ∈ S, Link N S x y → Link N S x z → y = z) ∧
  (∀ y ∈ S, ∀ z ∈ S, Link N S y x → Link N S z x → y = z)

inductive Pruned (N : Network V α) (K : Finset α) : Finset V → Prop
  | start : Pruned N K (live N K)
  | step {S : Finset V} {x : V} :
    Pruned N K S → Contractible N S x → Pruned N K (S.erase x)

def Normalized (N : Network V α) (K : Finset α) (S : Finset V) :=
  Pruned N K S ∧ ∀ x, ¬Contractible N S x

/-- Unsubdivided labelled subgraph after restriction. The root can move. -/
def included (N : Network V α) (S : Finset V) (T : Network W α) :=
  ∃ f : W → V, (∀ x ∈ T.vertices, f x ∈ S) ∧ Set.InjOn f (T.vertices : Set W) ∧
    (∀ x a, T.label x = some a → N.label (f x) = some a) ∧
    ∀ x y, Edge T x y → Link N S (f x) (f y)

variable [DecidableEq α]

def Literal {X : Type} [DecidableEq X]
    (N : Network V α) (M : Network W α) (T : Network X α) (K : Finset α) :=
  IsReduced T ∧ K ⊆ Labels N ∩ Labels M ∧ Labels T ⊆ K ∧
    (∃ S, Normalized N K S ∧ included N S T) ∧
    (∃ D, Normalized M K D ∧ included M D T)

def StrictOpt (N : Network V α) (M : Network W α) :=
  ((Labels N ∩ Labels M).powerset.filter fun G =>
    ∃ T : Network ℕ α, Labels T = G ∧ ∃ K, Literal N M T K).sup Finset.card

end
end MasnHardnessChallenge
