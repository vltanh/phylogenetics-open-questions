module

public import PairwiseBlob.GraphDefs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

noncomputable section

namespace PairwiseBlob.Network

open Finset

abbrev Arcs (V : Type) := Finset (V × V)
abbrev Lengths (V : Type) := V × V → ℝ
abbrev Distances (α : Type) := α → α → Set ℝ

variable {α V : Type} [DecidableEq V]

/-- A directed leg records its vertices and its arcs. -/
inductive Leg (G : DAG V) : V → V → Finset V → Arcs V → Prop
  | base (v) : Leg G v v {v} ∅
  | step {u v w P E} : Leg G u v P E → G.edge v w →
      Leg G u w (insert w P) (insert (v,w) E)

/-- The arms of a simple up-down path meet exactly at their highest vertex. -/
def Trek (G : DAG V) (a b : V) (E : Arcs V) :=
  ∃ t P Q F H, Leg G t a P F ∧ Leg G t b Q H ∧
    (∀ z ∈ P, z ∈ Q → z = t) ∧ E = F ∪ H

def total (l : Lengths V) (E : Arcs V) := ∑ e ∈ E, l e

def Model.data (N : Model α V) (l : Lengths V) : Distances α :=
  fun a b => {x | ∃ E, Trek N.toDAG (N.taxon a) (N.taxon b) E ∧ x = total l E}

def Model.Internal (N : Model α V) (e : V × V) :=
  N.edge e.1 e.2 ∧ ∀ a, e.2 ≠ N.taxon a

/-- A new internal arc occurs in the second pair of supports. -/
def Intrusion (N : Model α V) (E F U W : Arcs V) :=
  ∃ e, N.Internal e ∧ e ∈ U ∪ W ∧ e ∉ E ∪ F

def contrast (l : Lengths V) (E F U W : Arcs V) :=
  (total l E + total l F) - (total l U + total l W)

/-- Separation is required only when a new internal arc occurs. -/
def Gap (N : Model α V) (l : Lengths V) (δ : ℝ) :=
  ∀ E F U W, Intrusion N E F U W → δ < |contrast l E F U W|

def sumset (S T : Set ℝ) := {x | ∃ s ∈ S, ∃ t ∈ T, x = s + t}

def Balanced (D : Distances α) (A B : Finset α) :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ B, ∀ d ∈ B,
    sumset (D a c) (D b d) = sumset (D a d) (D b c)

def Close (D D' : Distances α) (ε : ℝ) :=
  ∀ a b, ∀ x ∈ D a b, ∃ y ∈ D' a b, |x - y| ≤ ε

def Test (D : Distances α) (A B : Finset α) (τ : ℝ) :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ B, ∀ d ∈ B, ∀ x ∈ D a c, ∀ y ∈ D b d,
    ∃ u ∈ D a d, ∃ w ∈ D b c, |(x + y) - (u + w)| ≤ τ

/-- Node heights for an ultrametric length assignment. -/
structure Clock (N : Model α V) (l : Lengths V) (h : V → ℝ) : Prop where
  leaves : ∀ a, h (N.taxon a) = 0
  edge : ∀ {x y}, N.edge x y → l (x,y) = h x - h y
  mono : ∀ {x y}, N.edge x y → h y ≤ h x

/-- A margin for bridges of the ancestor graph on the observed taxa. -/
def BridgesAbove (N : Model α V) (l : Lengths V) (Y : Finset α) (δ : ℝ) :=
  ∀ U, N.Boundary Y U → ∀ x y, N.edge x y → N.Active Y y →
    ¬(U x ↔ U y) → (∀ a, y ≠ N.taxon a) → δ < l (x,y)

/-- A strict gap between the upper within-side and lower across-side distances. -/
def Lower (D : Distances α) (A B : Finset α) (τ : ℝ) :=
  ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ c ∈ A, ∀ d ∈ B,
    ∀ x ∈ D a b, ∀ y ∈ D c d, x + τ < y

end PairwiseBlob.Network
