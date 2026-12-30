module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Ring

set_option autoImplicit false

@[expose] public section

namespace WeightedOrchardMu

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A binary fork has no charge. At a unary vertex the charge is the
original indegree minus one, including an incident external root arc. -/
structure Circuit (V : Type*) [Fintype V] [DecidableEq V] where
  child : V → Finset V
  charge : V → ℕ
  outside : V → ℕ
  rank : V → ℕ
  below (x y : V) : y ∈ child x → rank y < rank x
  degree (v : V) : #{u | v ∈ child u} + outside v = charge v + 1
  shape (v : V) :
    ((child v = ∅ ∨ (child v).card = 2) ∧ charge v = 0) ∨
    ((child v).card = 1 ∧ 0 < charge v)
  path : V → V → ℕ
  first (x t : V) : path x t =
    (if x = t then 1 else 0) + ∑ y ∈ child x, path y t
  last (x t : V) : path x t =
    (if x = t then 1 else 0) + ∑ y, if t ∈ child y then path x y else 0

namespace Circuit

variable (G : Circuit V)

def weight (v : V) : ℕ := ∑ u, G.path v u * G.charge u

def tips : Finset V := univ.filter fun v => G.child v = ∅

def closed (S : Finset V) : Prop := ∀ x ∈ S, G.child x ⊆ S

def port (S : Finset V) (x t : V) : ℕ :=
  (if x = t then 1 else 0) + ∑ y ∈ Sᶜ, if t ∈ G.child y then G.path x y else 0

def cost (S : Finset V) (x : V) : ℕ := ∑ y ∈ Sᶜ, G.path x y * G.charge y

def size (S : Finset V) (x : V) : ℕ := ∑ a ∈ S, G.port S x a

/-- A ready vertex has processed children, including one with no other
unprocessed parent. -/
def ready (S : Finset V) (p : V) : Prop :=
  p ∉ S ∧ G.child p ⊆ S ∧
    ∃ a ∈ G.child p, ∀ y ∉ S, a ∈ G.child y → y = p

inductive Order : Finset V → Prop
  | done : Order univ
  | step {S : Finset V} {p : V} : G.ready S p → Order (insert p S) → Order S

/-- A common indexing matches the leaf-labelled rows and external root incidences. -/
def Aligned (H : Circuit V) : Prop :=
  G.tips = H.tips ∧ G.outside = H.outside ∧ G.weight = H.weight ∧
  ∀ a ∈ G.tips, ∀ x, G.path x a = H.path x a

structure Known (H : Circuit V) (S : Finset V) : Prop where
  gc : G.closed S
  hc : H.closed S
  leaf : G.tips ⊆ S
  other : H.tips ⊆ S
  ext : G.outside = H.outside
  weights : G.weight = H.weight
  children (x : V) : x ∈ S → G.child x = H.child x
  charges (x : V) : x ∈ S → G.charge x = H.charge x
  columns (a : V) : a ∈ S → ∀ x, G.path x a = H.path x a

variable {I : Type*}

/-- A labelling covers precisely the terminal vertices. -/
abbrev Labelling (I : Type*) := I ≃ {a // a ∈ G.tips}

def readout (l : G.Labelling I) (x : V) : ℕ × ℕ × (I → ℕ) :=
  (G.outside x, G.weight x, fun i => G.path x (l i).val)

def compact (l : G.Labelling I) : Multiset (ℕ × ℕ × (I → ℕ)) :=
  univ.val.map (G.readout l)

end Circuit
end WeightedOrchardMu
