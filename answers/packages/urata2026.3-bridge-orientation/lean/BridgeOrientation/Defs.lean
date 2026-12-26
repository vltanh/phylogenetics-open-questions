import Mathlib

open scoped BigOperators

namespace BridgeOrientation

variable {V I : Type*} {m k : ℕ}

structure RootedOrientation (V : Type*) where
  root : V
  arc : V → V → Prop
  order : V → ℕ
  forwards : ∀ v w, arc v w → order v < order w

noncomputable def indegree [Fintype V] (D : RootedOrientation V) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun u => D.arc u v).card

noncomputable def internalArcCount [Fintype V] (D : RootedOrientation V)
    (B : Finset V) : ℕ := by
  classical
  exact ((B ×ˢ B).filter fun e => D.arc e.1 e.2).card

noncomputable def enteringArcCount [Fintype V] [DecidableEq V] (D : RootedOrientation V)
    (B : Finset V) : ℕ := by
  classical
  exact ((Finset.univ ×ˢ B).filter fun e => e.1 ∉ B ∧ D.arc e.1 e.2).card

noncomputable def reticulations [Fintype V] (D : RootedOrientation V) : Finset V := by
  classical
  exact Finset.univ.filter fun v => indegree D v = 2

def IsOrientation (D : RootedOrientation V) (adjacent : V → V → Prop) : Prop :=
  ∀ u v, adjacent u v ↔
    (D.arc u v ∧ ¬ D.arc v u) ∨ (D.arc v u ∧ ¬ D.arc u v)

noncomputable def IsBinary [Fintype V] [DecidableEq V]
    (D : RootedOrientation V) : Prop :=
  indegree D D.root = 0 ∧
    ∀ v, v ≠ D.root → indegree D v = 1 ∨ indegree D v = 2

def Allocated [DecidableEq V] [Fintype I] [DecidableEq I]
    (parts : I → Finset V) (rank : I → ℕ) (S : Finset V) : Prop :=
  S ⊆ Finset.univ.biUnion parts ∧
    ∀ i, (S ∩ parts i).card = rank i

def IsClique (edge : Fin m → Fin m → Prop) (p : Fin k → Fin m) : Prop :=
  ∀ i j, i < j → edge (p i) (p j)

def AcceptsSelector [Fintype V] [DecidableEq V] (edge : Fin m → Fin m → Prop)
    (root : V) (option : Fin k → Fin m → V) (D : RootedOrientation V) : Prop :=
  D.root = root ∧ ∃ p : Fin k → Fin m,
    (∀ i a, option i a ∈ reticulations D ↔ a = p i) ∧ IsClique edge p

def storageVertices (m : ℕ) : ℕ := 8 * m.choose 2 + 9

def selectorVertices (m k : ℕ) : ℕ := k * (2 * m + 2) + storageVertices m + 3

def selectorEdges (m k : ℕ) : ℕ := k * (2 * m + 2) + storageVertices m + k + 2

end BridgeOrientation
