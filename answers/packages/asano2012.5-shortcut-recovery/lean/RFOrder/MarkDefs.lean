module

public import RFOrder.ReconDefs

@[expose] public section

namespace RFOrder

open Relation Finset

def Join {V L : Type} (G : Net V L) (h : V → Prop) (x y : V) : Prop :=
  cover G x y ∨ cover G y x ∧ h x

structure ClosedMarks {V L : Type} (G : Net V L) (seed h : V → Prop) : Prop where
  init : ∀ v, seed v → h v
  multi : ∀ v, TwoIn (cover G) v → h v
  unary : ∀ v, (∃! u, cover G v u) → h v
  parent : ∀ x y, cover G x y → (∀ z, cover G z y → z = x) → h y → h x
  back : ∀ x y, cover G x y → ReflTransGen (Join G h) y x → h y

def leastMarks {V L : Type} (G : Net V L) (seed : V → Prop) (v : V) : Prop :=
  ∀ h, ClosedMarks G seed h → h v

def Admits {V L : Type} (G : Net V L) (h : V → Prop) : Prop :=
  (∀ y, h y → ∃ x, cover G x y) ∧
  (∀ x, (∃ i, G.tip i = x) ∨ ∃ y, cover G x y ∧ ¬ h y)

noncomputable section
open scoped Classical

def beforeSet {V L : Type} [Fintype V] (G : Net V L) (h : V → Prop) (v : V) :=
  univ.filter fun x => ReflTransGen (Join G h) x v

def stampFor {V L : Type} [Fintype V] (G : Net V L) (h : V → Prop) (v : V) : ℕ :=
  (beforeSet G h v).card

def maximalArcs {V L : Type} [Fintype V] (G : Net V L) (h : V → Prop) (x y : V) :=
  cover G x y ∨ Free G h (stampFor G h) x y

end

end RFOrder
