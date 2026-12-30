module

public import MasnHardness.Draft

set_option autoImplicit false

@[expose] public section

namespace MasnHardnessChallenge
noncomputable section
open Finset
open scoped Classical

inductive Form (α : Type)
  | leaf (a : α)
  | fork (l r : Form α)
deriving DecidableEq

variable {V α : Type} [DecidableEq V] {N : Network V α}

def Form.head : Form α → Option α
  | .leaf a => some a
  | .fork _ _ => none

def Form.size : Form α → ℕ
  | .leaf _ => 1
  | .fork l r => l.size + r.size + 1

inductive Child : Form α → Form α → Prop
  | left (l r : Form α) : Child (.fork l r) l
  | right (l r : Form α) : Child (.fork l r) r

inductive Span (N : Network V α) : Set V → V → Form α → Prop
  | tip {A u a} (hu : u ∈ A) (h : N.label u = some a) : Span N A u (.leaf a)
  | pass {A u v t} (hu : u ∈ A) (e : (u,v) ∈ N.arcs)
      (h : Span N A v t) : Span N A u t
  | fork {A u v w l r B C} (hu : u ∈ A) (e : (u,v) ∈ N.arcs) (f : (u,w) ∈ N.arcs)
      (i : B ⊆ A) (j : C ⊆ A) (d : Disjoint B C)
      (x : Span N B v l) (y : Span N C w r) : Span N A u (.fork l r)

def realizes (N : Network V α) (t : Form α) := ∃ u, Span N Set.univ u t

variable [DecidableEq α]

def Form.tags : Form α → Finset α
  | .leaf a => {a}
  | .fork l r => l.tags ∪ r.tags

def Form.nodes : Form α → Finset (Form α)
  | .leaf a => {.leaf a}
  | .fork l r => insert (.fork l r) (l.nodes ∪ r.nodes)

def Form.sound : Form α → Prop
  | .leaf _ => True
  | .fork l r => l.sound ∧ r.sound ∧ Disjoint l.tags r.tags

def treeOpt {W : Type} [DecidableEq W] (N : Network V α) (P : Network W α) :=
  (((Labels N) ∩ (Labels P)).powerset.filter fun S =>
    ∃ q : Form α, q.tags = S ∧ realizes N q ∧ realizes P q).sup Finset.card

end
end MasnHardnessChallenge
