module

public import BlockParsimony.Travel
public import BlockParsimony.Zones

set_option autoImplicit false

@[expose] public section

namespace BlockParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

variable {V B : Type}

def partOf (g : Net V) (vs : List V) (P : Partition V B) (b : B) : Piece V :=
  ⟨vs.filter (fun u => decide (P.tag u = b)),P.before g b⟩

def Scheduled (g : Net V) (vs : List V) (k : ℕ) (l : List (Piece V)) :=
  g.Ordered (layout l) ∧ Piece.legal g l ∧ (layout l).toFinset = vs.toFinset ∧
  ∀ p ∈ l, (p.bits g).card ≤ k

/-- A region between a single outside parent and a single outgoing bridge. -/
structure Passage (V : Type) where
  interior : Finset V
  fromNode : V
  toNode : V

def Passage.keep (b : Passage V) (vs : List V) := vs.toFinset \ b.interior

structure SingleExit (b : Passage V) (g : Net V) (vs : List V) : Prop where
  order : g.Ordered vs
  subset : b.interior ⊆ vs.toFinset
  source : b.fromNode ∉ b.interior
  endpt : b.toNode ∈ b.keep vs
  incoming : ∀ v ∈ b.interior, ∀ i, g.parent v i ∈ b.interior ∨ g.parent v i = b.fromNode
  bridge : ∀ i, g.parent b.toNode i ∈ b.interior
  separate : ∀ v ∈ b.keep vs, v ≠ b.toNode → ∀ i, g.parent v i ∉ b.interior

def bypass (b : Passage V) (g : Net V) : Net V :=
  ⟨g.sink,fun v i => if v = b.toNode then b.fromNode else g.parent v i⟩

def stretch {A : Type} (b : Passage V) (g : Net V) (x : V → A) := fun u =>
  if u ∈ b.interior then (if b.fromNode = g.sink then x b.toNode else x b.fromNode)
  else x u

def sharedCost {V I : Type} [Fintype I] (f : I → Switch V → ℕ) (s : Switch V) :=
  ∑ i, f i s

def batchScore {V I R : Type} [Fintype I] [Fintype R] (π : I → R)
    (f : I → Switch V → ℕ) :=
  ∑ r, mn fun t : Switch V => ∑ i with π i = r, f i t

end
end BlockParsimony
