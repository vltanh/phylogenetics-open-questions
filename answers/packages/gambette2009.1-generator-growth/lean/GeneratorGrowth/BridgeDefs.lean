module

public import GeneratorGrowth.Defs

@[expose] public section
noncomputable section

namespace GeneratorGrowth
open Finset
attribute [local instance] Classical.propDecidable

variable {V : Type*} [DecidableEq V]

/-- The unique crossing arc goes into the chosen set with multiplicity one. -/
def Pendant (G : Raw V) (S : Finset V) (x y : V) : Prop :=
  x ∉ S ∧ y ∈ S ∧ (G x y).val = 1 ∧
    ∀ u v, Edge G u v → ((u ∈ S ↔ v ∈ S) ∨ u = x ∧ v = y)

def Branch (G : Raw V) (S : Finset V) : Prop := ∃ x y, Pendant G S x y

def Terminal (G : Raw V) (S : Finset V) : Prop :=
  Branch G S ∧ ∀ T, Branch G T → T ⊆ S → S ⊆ T

def Preserves (G : Raw V) (p : Equiv.Perm V) : Prop := ∀ u v, G u v = G (p u) (p v)

def orbitOf (p : Equiv.Perm V) (S : Finset V) : Set (Finset V) :=
  {T | ∃ i : ℕ, S.map (p^i).toEmbedding = T}

def inside (G : Raw V) (S : Finset V) : Raw S := fun u v => G u.1 v.1

variable [Fintype V]

def blocks (G : Raw V) (p : Equiv.Perm V) : Finset (Set (Finset V)) := by
  classical
  exact (univ.filter (Terminal G)).image (orbitOf p)

def markWeight (G : Raw V) (p : Equiv.Perm V) : ℤ :=
  ∑ U ∈ (blocks G p).powerset, (-1 : ℤ)^U.card

def Candidate (k : ℕ) (G : Raw V) : Prop :=
  (∃ r, RootPattern G r) ∧ Ranked G ∧
  (∀ v, ¬(indegree G v = 1 ∧ outdegree G v = 0)) ∧
  (univ.filter (fun v => indegree G v = 2)).card = k

def signedCount (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) : ℤ :=
  ∑ G : {G : Raw V // Candidate k G}, ∑ p : {p // Preserves G.1 p}, markWeight G.1 p.1

end GeneratorGrowth
