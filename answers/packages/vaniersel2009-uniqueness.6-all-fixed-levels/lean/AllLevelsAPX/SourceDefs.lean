module

public import AllLevelsAPX.GeometryDefs

@[expose] public section

noncomputable section
namespace AllLevelsAPX
open Finset
open scoped Classical BigOperators

/-- Both orientations of each edge belong to A. -/
structure Instance where
  n : ℕ
  A : Arcs
  positive : 0 < n
  bounded : ∀ e ∈ A, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2
  symmetric : ∀ e ∈ A, e.swap ∈ A
  supported : ∀ v < n, ∃ u, (v,u) ∈ A
  degree : ∀ v, (A.filter (fun e => e.1 = v)).card ≤ 3

namespace Instance

def Covers (G : Instance) (C : Finset ℕ) :=
  C ⊆ range G.n ∧ ∀ e ∈ G.A, e.1 ∈ C ∨ e.2 ∈ C

def cost (G : Instance) := sInf {c | ∃ C, G.Covers C ∧ C.card = c}

def port (G : Instance) (v u : ℕ) :=
  (G.A.filter (fun e => e.1 = v ∧ e.2 < u)).card

def chainEdges (G : Instance) :=
  (range G.n ×ˢ range 5).image fun e => (6*e.1+e.2,6*e.1+e.2+1)

def cross (G : Instance) (e : ℕ × ℕ) :=
  (6*e.1+(5-G.port e.1 e.2),6*e.2+G.port e.2 e.1)

def source (G : Instance) : Digraph :=
  ⟨6*G.n,(G.chainEdges ∪ G.A.image G.cross).toList⟩

def losses (D : Digraph) (r : ℕ → ℕ) :=
  D.A.toFinset.filter fun e => ¬r e.1 < r e.2

def extract (G : Instance) (r : ℕ → ℕ) :=
  (losses G.source r).image (fun e => e.1 / 6)

def tier (C : Finset ℕ) (v : ℕ) :=
  if v/6 ∈ C then if v%6<3 then 3 else 0 else if v%6<3 then 1 else 2

def encode (G : Instance) (C : Finset ℕ) (v : ℕ) :=
  tier C v * (6*G.n) + v

end Instance

end AllLevelsAPX
