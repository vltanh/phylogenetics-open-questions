module

public import Regularization.Model

@[expose] public noncomputable section

namespace Regularization

open Finset
universe u

/-- A finite DAG in the order of reachability, with descendants below ancestors. -/
structure DAG (Leaf : Type u) where
  Vertex : Type u
  [order : PartialOrder Vertex]
  [finite : Finite Vertex]
  tip : Leaf → Vertex
  labels : Function.Injective tip
  sink : ∀ v x, v ≤ tip x → v = tip x
  covers : ∀ v, ∃ x, tip x ≤ v

attribute [instance] DAG.order DAG.finite

variable {Leaf : Type u} [DecidableEq Leaf]

/-- Index the non-strict full relation by all singleton and doubleton label sets. -/
abbrev Locus (Leaf : Type u) [DecidableEq Leaf] := Leaf ⊕ PairMask Leaf

def locusSet : Locus Leaf → Finset Leaf
  | .inl x => {x}
  | .inr p => p.val

namespace DAG

def ancestors (G : DAG Leaf) (A : Finset Leaf) : Set G.Vertex :=
  {v | ∀ x ∈ A, G.tip x ≤ v}

def IsLCA (G : DAG Leaf) (A : Finset Leaf) (v : G.Vertex) : Prop :=
  IsLeast (G.ancestors A) v

def full (G : DAG Leaf) (p q : Locus Leaf) : Prop :=
  ∃ v w, G.IsLCA (locusSet p) v ∧ G.IsLCA (locusSet q) w ∧ v ≤ w

def sparse (G : DAG Leaf) (p q : PairMask Leaf) : Prop :=
  (p.val ∩ q.val).card = 1 ∧ G.full (.inr p) (.inr q)

def relevant (G : DAG Leaf) (v : G.Vertex) : Prop :=
  ∃ p : Locus Leaf, G.IsLCA (locusSet p) v

/-- Isomorphism of the retained reachability orders fixing every taxon. -/
def regIso (G H : DAG Leaf) : Prop :=
  ∃ f : {v // G.relevant v} ≃o {w // H.relevant w},
    ∀ v x, v.val = G.tip x → (f v).val = H.tip x

variable [Fintype Leaf]

def cluster (G : DAG Leaf) (v : G.Vertex) : Finset Leaf := by
  classical
  exact univ.filter (fun x => G.tip x ≤ v)

def table (G : DAG Leaf) : MaskTable Leaf := by
  classical
  exact fun p => if h : ∃ v, G.IsLCA p.val v then some (G.cluster h.choose) else none

end DAG

variable [Fintype Leaf]

def addPairs (t : MaskTable Leaf) (ps : Finset (PairMask Leaf)) : MaskTable Leaf :=
  fun p => if p ∈ ps then some p.val else t p

def NoChange (view : PairMask Leaf → PairMask Leaf → Prop) : Prop :=
  (∀ p, leastTable view p = none → ¬ ExactView view (AddSupport (leastTable view) p)) ∧
  (∀ p a x, leastTable view p = some a → x ∉ a →
     ¬ ExactView view (Expand (leastTable view) p x))

end Regularization
