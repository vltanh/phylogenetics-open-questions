module

public import Mathlib

open scoped BigOperators

@[expose] public noncomputable section

namespace BlobSupport
attribute [local instance] Classical.propDecidable

variable {V : Type*} {C : V → Type*}

def centre (toward : V → V → V) (accept : (u : V) → C u → V → Prop)
    (choice : (u : V) → C u) (candidate : V) : Prop :=
  ∀ u, u ≠ candidate → accept u (choice u) (toward u candidate)

def owner (toward : V → V → V) (parent : V → Option V)
    (accept : (u : V) → C u → V → Prop) (choice : (u : V) → C u) (candidate : V) : Prop :=
  centre toward accept choice candidate ∧
    ∀ p, parent candidate = some p → ¬ accept candidate (choice candidate) p

def localCondition (toward : V → V → V) (parent : V → Option V)
    (accept : (u : V) → C u → V → Prop) (ownerVertex localVertex : V)
    (choice : C localVertex) : Prop :=
  if localVertex = ownerVertex then
    ∀ p, parent localVertex = some p → ¬ accept localVertex choice p
  else accept localVertex choice (toward localVertex ownerVertex)

def mass [Fintype V] (w : Sigma C → ℚ) (choice : (u : V) → C u) : ℚ :=
  ∏ v, w ⟨v, choice v⟩

def partition [Fintype V] [Fintype ((u : V) → C u)]
    (toward : V → V → V) (accept : (u : V) → C u → V → Prop) (w : Sigma C → ℚ) : ℚ :=
  ∑ choice, if ∃ v, centre toward accept choice v then mass w choice else 0

def localMass [Fintype V] [∀ u, Fintype (C u)]
    (condition : (u : V) → C u → Prop) (w : Sigma C → ℚ) (v : V) : ℚ :=
  ∑ choice : C v, if condition v choice then w ⟨v, choice⟩ else 0

def entryMessage [Fintype V] [∀ u, Fintype (C u)] [DecidableEq V]
    (toward : V → V → V) (accept : (u : V) → C u → V → Prop)
    (w : Sigma C → ℚ) (side : Finset V) (target : V) : ℚ :=
  ∏ v ∈ side, localMass (fun u c => accept u c (toward u target)) w v

def templateMass [Fintype V] [Fintype ((u : V) → C u)]
    (toward : V → V → V) (accept : (u : V) → C u → V → Prop)
    (w : Sigma C → ℚ) (v : V) (entry : C v) : ℚ :=
  ∑ choice, if (∃ u, centre toward accept choice u) ∧ choice v = entry then mass w choice else 0

def witnessWeight (x : Fin 3) : ℚ := if x = 0 then 4 else 3

def witnessAllowed (x y : Fin 3) : Prop := x ≠ 0 ∨ y ≠ 0

end BlobSupport
