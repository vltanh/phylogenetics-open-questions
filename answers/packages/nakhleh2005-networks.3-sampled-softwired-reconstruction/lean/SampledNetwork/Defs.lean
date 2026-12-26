import Mathlib

set_option autoImplicit false

open scoped BigOperators

namespace SampledNetwork

noncomputable section

variable {V X : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]

structure Network (V X : Type) [Fintype V] where
  arc : V → V → Prop
  root : V
  leaf : X ↪ V

def reach (arc : V → V → Prop) (u v : V) : Prop :=
  u = v ∨ Relation.TransGen arc u v

def Network.indegree (N : Network V X) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun u => N.arc u v)).card

def Network.outdegree (N : Network V X) (u : V) : ℕ := by
  classical
  exact (Finset.univ.filter (N.arc u)).card

def Network.retic (N : Network V X) (v : V) : Prop :=
  N.indegree v = 2

def Network.binaryTreeChild (N : Network V X) : Prop :=
  (∀ v, ¬Relation.TransGen N.arc v v) ∧
  (∀ v, reach N.arc N.root v) ∧
  N.indegree N.root = 0 ∧ N.outdegree N.root = 2 ∧
  (∀ v, N.outdegree v = 0 ↔ ∃ x, N.leaf x = v) ∧
  (∀ x, N.indegree (N.leaf x) = 1) ∧
  (∀ v, v ≠ N.root → 0 < N.outdegree v →
    (N.indegree v = 1 ∧ N.outdegree v = 2) ∨
    (N.indegree v = 2 ∧ N.outdegree v = 1)) ∧
  (∀ v, 0 < N.outdegree v → ∃ w, N.arc v w ∧ N.indegree w = 1)

def Network.bridge (N : Network V X) (u v : V) : Prop :=
  N.arc u v ∧ ¬reach
    (fun a b => (N.arc a b ∨ N.arc b a) ∧ (a, b) ≠ (u, v) ∧ (b, a) ≠ (u, v)) u v

/-- In a binary network, each nonsingleton component of the nonbridge edges is a blob. -/
def Network.block (N : Network V X) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (reach (fun a b =>
    (N.arc a b ∧ ¬N.bridge a b) ∨ (N.arc b a ∧ ¬N.bridge b a)) v)

def Network.blocks (N : Network V X) : Finset (Finset V) :=
  Finset.univ.image N.block

def Network.levelAtMost (N : Network V X) (k : ℕ) : Prop := by
  classical
  exact ∀ B ∈ N.blocks, (B.filter N.retic).card ≤ k

def Network.legalSwitch (N : Network V X) (s : V → V) : Prop :=
  ∀ v, N.retic v → N.arc (s v) v

def Network.switchArcs (N : Network V X) (s : V → V) (u v : V) : Prop :=
  N.arc u v ∧ (N.retic v → s v = u)

def Network.projectedClusters (N : Network V X) (s : V → V) (S : Finset X) :
    Finset (Finset X) := by
  classical
  exact ((Finset.univ : Finset V).image (fun v =>
    S.filter (fun x => reach (N.switchArcs s) v (N.leaf x)))).filter
      (fun C => C.Nonempty ∧ C ≠ S)

def Network.softwired (N : Network V X) : Finset (Finset X) := by
  classical
  exact Finset.univ.filter
    (fun C => ∃ s, N.legalSwitch s ∧ C ∈ N.projectedClusters s Finset.univ)

def Network.selectedOutlets (N : Network V X) (B : Finset V) (S : Finset X) :
    Finset (V × V) := by
  classical
  exact Finset.univ.filter (fun e =>
    e.1 ∈ B ∧ N.bridge e.1 e.2 ∧ ∃ x ∈ S, reach N.arc e.2 (N.leaf x))

def Network.activeBlocks (N : Network V X) (S : Finset X) : Finset (Finset V) :=
  N.blocks.filter (fun B => 1 < B.card ∧ 3 ≤ (N.selectedOutlets B S).card)

def Network.restrictions (N : Network V X) (S : Finset X) :
    Finset (Finset (Finset X)) := by
  classical
  exact (Finset.univ.filter N.legalSwitch).image
    (fun s => N.projectedClusters s S)

def eventMass {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (event : Ω → Prop) : ℝ := by
  classical
  exact ∑ x ∈ Finset.univ.filter event, w x

def productMass {m : ℕ} {Ω : Type} [Fintype Ω]
    (w : Fin m → Ω → ℝ) (event : (Fin m → Ω) → Prop) : ℝ :=
  eventMass (fun sample => ∏ i, w i (sample i)) event

def countIn {m : ℕ} {P : Type} [DecidableEq P]
    (records : Fin m → Finset P) (p : P) : ℕ :=
  (Finset.univ.filter (fun i => p ∈ records i)).card

def changeCount {m : ℕ} {P : Type} [DecidableEq P]
    (base changed : Fin m → Finset P) : ℕ :=
  (Finset.univ.filter (fun i => base i ≠ changed i)).card

def recovered {m : ℕ} {P : Type} [Fintype P] [DecidableEq P]
    (b : ℕ) (records : Fin m → Finset P) : Finset P :=
  Finset.univ.filter (fun p => b < countIn records p)

abbrev Flags (m g : ℕ) := Fin m → Fin g → Bool

def reveal {m g : ℕ} (bits : Fin g → Bool) (flags : Flags m g) :
    Fin m → Fin g → Option Bool :=
  fun i j => if flags i j then some (bits j) else none

def flagMass {m g : ℕ} (η : ℝ) (flags : Flags m g) : ℝ :=
  ∏ i, ∏ j, if flags i j then η else (1 - η)

end

end SampledNetwork
