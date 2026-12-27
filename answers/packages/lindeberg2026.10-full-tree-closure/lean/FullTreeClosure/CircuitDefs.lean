module

public import FullTreeClosure.OrderDefs

set_option autoImplicit false

@[expose] public section

namespace FullTreeClosureDraft
open Finset Relation

structure Circuit (N : Type*) where
  pred : N → Bool → N
  irref : ∀ v b, pred v b ≠ v
  split : ∀ v, pred v false ≠ pred v true
  outgoing : ∀ u, ∃ v b, pred v b = u

namespace Circuit

variable {N : Type*} [DecidableEq N] (D : Circuit N)

def Hits (S : Finset N) : Prop :=
  ∀ T : Set N, T.Nonempty → (∀ v ∈ T, ∃ b, D.pred v b ∈ T) → ∃ v ∈ S, v ∈ T

abbrev Leaf (N : Type*) := Option N × Bool

def pair (v : Option N) : Label (Leaf N) :=
  ⟨{(v,false),(v,true)},by rw [card_pair (by simp)];omega⟩

def active (p : Label (Leaf N)) := p.val.card = 1 ∨ ∃ v, p = pair v

noncomputable def tag (p : Label (Leaf N)) : Option N :=
  (Classical.choose (card_pos.mp p.property.1)).1

variable [Fintype N]

def layer : Option N → Finset (Leaf N)
  | none => univ
  | some u => univ.filter fun e => ∃ v, e.1 = some v ∧ (v = u ∨ D.pred v e.2 = u)

noncomputable def mask (p : Label (Leaf N)) : Finset (Leaf N) :=
  if p.val.card = 1 then p.val else D.layer (tag p)

noncomputable def order (p q : Label (Leaf N)) : Prop :=
  active p ∧ active q ∧ p.val ⊆ D.mask q

def mandatory : Finset (Comparison (Leaf N)) :=
  (univ : Finset (N × Bool)).image fun e =>
    (diagonal (some e.1,e.2),pair (some (D.pred e.1 e.2)))

def seeds (S : Finset N) : Finset (Comparison (Leaf N)) :=
  S.image fun v => (pair (some v),pair none)

def arcs (S : Finset N) : Finset (Comparison (Leaf N)) := D.mandatory ∪ seeds S

noncomputable def selected (A : Finset (Comparison (Leaf N))) : Finset N :=
  eraseNone ((A.filter fun a => a.2 = pair none).image fun a => tag a.1)

end Circuit

end FullTreeClosureDraft
