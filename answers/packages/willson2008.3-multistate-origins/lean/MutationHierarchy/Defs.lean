module

public import Mathlib

@[expose] public section

namespace MutationHierarchy

variable {V E G N S : Type} [DecidableEq E]

def parental (parents : V → Finset V) (history : V → Finset E) (v : V) : Finset E :=
  (parents v).biUnion history

def newEvents (parents : V → Finset V) (history : V → Finset E) (v : V) : Finset E :=
  history v \ parental parents history v

/-- The local event form of SH1–SH5 on a rooted acyclic network.
The source's topology and observation conditions are separate. -/
def EventModel (parents : V → Finset V) (root : V) (history : V → Finset E) : Prop :=
  history root = ∅ ∧
  (∀ u v, u ≠ v → Disjoint (newEvents parents history u) (newEvents parents history v)) ∧
  (∀ v, (parents v).card = 1 → parental parents history v ⊆ history v) ∧
  (∀ v p, 2 ≤ (parents v).card → p ∈ parents v →
    newEvents parents history p ⊆ history v)

def StateModel (parents : V → Finset V) (root : V)
    (encode : G ↪ Finset E) (genomes : V → G) : Prop :=
  EventModel parents root (fun v => encode (genomes v))

def Agrees (sampled : Set V) (a b : V → G) : Prop :=
  ∀ v ∈ sampled, a v = b v

def IsDecoded (encode : G ↪ Finset E) (carriers : V → Finset E)
    (genomes : V → G) : Prop :=
  ∀ v, encode (genomes v) = carriers v

/-- Individual state appearances originate at most once when a vertex changes state. -/
def Fresh (root : V) (parent : V → V) (state : V → S) : Prop :=
  ∀ u v, u ≠ root → v ≠ root → state u ≠ state (parent u) →
    state v ≠ state (parent v) → state u = state v → u = v

def firstTree : Fin 5 → Fin 5 := ![0, 0, 1, 1, 0]

def secondTree : Fin 5 → Fin 5 := ![0, 0, 1, 0, 1]

def alphabetHistory : Fin 5 → Fin 4 := ![0, 1, 1, 2, 3]

def alternateHistory : Fin 5 → Fin 4 := ![0, 0, 1, 2, 3]

def sampled : Set (Fin 5) := {v | v ≠ 1}

/-- The literal state changes allowed in the finite obstruction. -/
def LiteralStep (a b : Fin 4) : Prop :=
  a = b ∨ (a = 0 ∧ b ≠ 0) ∨ (a = 1 ∧ (b = 2 ∨ b = 3))

end MutationHierarchy
