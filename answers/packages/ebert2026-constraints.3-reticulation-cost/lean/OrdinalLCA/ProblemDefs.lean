module

public import OrdinalLCA.BoundDefs

open scoped Classical Topology

@[expose] public noncomputable section

namespace OrdinalLCA

open Finset

inductive Mode where
  | strict
  | weak
  | defined

structure Problem (X P : Type) where
  first : P → X
  second : P → X
  required : P → P → Prop
  forbidden : P → P → Prop
  mode : Mode

def conforms {X P : Type} (Q : Problem X P) {n : ℕ} (E : Edges n)
    (label : X ↪ Fin n) : Prop :=
  let atPair := fun p => LCA E (label (Q.first p)) (label (Q.second p))
  (∀ p q, Q.required p q → ∃ u v, atPair p u ∧ atPair q v ∧
    (if Relation.TransGen Q.required q p then u = v else Below E u v ∧ u ≠ v)) ∧
  (∀ p q, Q.forbidden p q →
    (Q.mode = .defined → ∃ u v, atPair p u ∧ atPair q v) ∧
    ∀ u v, atPair p u → atPair q v → Below E u v → u = v ∧ Q.mode ≠ .weak)

def rooted {n : ℕ} (E : Edges n) : Prop :=
  ∃ r, ∀ v, Below E v r

def network {X P : Type} (Q : Problem X P) {n : ℕ} (E : Edges n)
    (label : X ↪ Fin n) : Prop :=
  Topological E ∧ rooted E ∧ (∀ v, outdegree E v = 0 ↔ ∃ a, label a = v) ∧ conforms Q E label

def phylo {n : ℕ} (E : Edges n) : Prop :=
  ∀ v, outdegree E v = 1 → 2 ≤ indegree E v

def modelSize (X P : Type) [Fintype X] [Fintype P] : ℕ :=
  1 + Fintype.card X + 2 * Fintype.card P

def feasible {X P : Type} (Q : Problem X P) (budget : ℕ) : Prop :=
  ∃ (n : ℕ) (E : Edges n) (label : X ↪ Fin n),
    network Q E label ∧ phylo E ∧ branchMass E ≤ budget

def searchLimit (X P : Type) [Fintype X] [Fintype P] (budget : ℕ) : ℕ :=
  2 * (Fintype.card X + min budget (modelSize X P ^ 2)) - 1

def bounded {X P : Type} [Fintype X] [Fintype P] (Q : Problem X P) (budget : ℕ) : Prop :=
  ∃ (n : Fin (searchLimit X P budget + 1)) (E : Edges n.val) (label : X ↪ Fin n.val),
    network Q E label ∧ phylo E ∧ branchMass E ≤ budget

end OrdinalLCA
