module

public import FixedTreeParsimony.CutDefs

set_option autoImplicit false

@[expose] public section

namespace FixedTreeParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

def clockCompatible {α : Type} (τ : α → ℕ) (eq lt : α → α → Prop) :=
  (∀ u v, eq u v → τ u = τ v) ∧ ∀ u v, lt u v → τ u < τ v

/-- Odd bands are exact event times. Even bands stand for gaps. -/
def bandsCompatible {α : Type} (S : Finset α) (b : α → ℕ) (eq lt : α → α → Prop) :=
  (∀ v, b v ≤ 2 * S.card) ∧ (∀ v ∈ S, b v % 2 = 1) ∧
  (∀ u v, eq u v → b u = b v) ∧
  ∀ u v, lt u v → b u < b v ∨ (b u = b v ∧ b u % 2 = 0)

def childCost (Q : (Bool → ℕ) × (Bool → ℕ) × (Bool → ℕ)) :=
  threeComponentCost Q.1 Q.2.1 Q.2.2

abbrev Profile := (Bool → ℕ) × (Bool → ℕ) × (Bool → ℕ)

def blockPrice (I : Finset ℕ) (plain : ℕ → ℕ) (Q : ℕ → Profile) :=
  min (∑ j ∈ I, plain j) (∑ j ∈ I, childCost (Q j))

def attached (Q : Profile) (u x y z : Bool) : ℕ :=
  Q.1 x + Q.2.1 y + Q.2.2 z +
  (if x = u then 0 else 1) + (if y = u then 0 else 1) + (if z = u then 0 else 1)

def partitionBill (blocks : List (Finset ℕ)) (plain : ℕ → ℕ) (Q : ℕ → Profile) : ℕ :=
  (blocks.map fun I => blockPrice I plain Q).sum

def recordBill (I : Finset ℕ) (plain : ℕ → ℕ) (Q : ℕ → Profile) (m : ℕ) :=
  m = ∑ j ∈ I, plain j ∨
  ∃ u x y z : ℕ → Bool, m = ∑ j ∈ I, attached (Q j) (u j) (x j) (y j) (z j)

def permitted (select : Arc → Prop) (g : Augmentation) (d : Arc) :=
  ∀ e ∈ g.transfers, select e → e.2 ≠ d.2

def charge {m : ℕ} (onEdge : Fin m → Arc → Prop) (σ : Fin m → Vertex → Bool) (e : Arc) : ℕ :=
  (univ.filter (fun i => onEdge i e ∧ σ i e.1 ≠ σ i e.2)).card

def costByArc (g : Augmentation) {m : ℕ} (select : Fin m → Arc → Prop)
    (σ : Fin m → Vertex → Bool) : ℕ :=
  (∑ e ∈ g.vertical, charge (fun i => permitted (select i) g) σ e) +
  (∑ e ∈ g.transfers, charge select σ e)

def ArcDecision (g : Augmentation) (data : Alignment) (k : ℕ)
    (R : Fin data.length → Fin data.length → Prop) : Prop :=
  ∃ select : Fin data.length → Arc → Prop, ∃ σ : Fin data.length → Vertex → Bool,
    (∀ i j, R i j → select i = select j) ∧
    (∀ i v, v ∈ g.vertices → ∀ x, g.labels v = some x → σ i v = data.get i x) ∧
    costByArc g select σ ≤ k

end
end FixedTreeParsimony
