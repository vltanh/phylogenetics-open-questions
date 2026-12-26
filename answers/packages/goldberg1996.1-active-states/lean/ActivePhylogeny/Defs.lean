module

public import Mathlib

@[expose] public section

open scoped BigOperators

attribute [local instance] Classical.propDecidable

noncomputable section

namespace ActivePhylogeny

abbrev Row (k : ℕ) := Fin k → ℕ
abbrev Signature (k : ℕ) := Fin k → Option ℕ
abbrev State (k : ℕ) := Fin k × ℕ
abbrev LabeledEdge (k : ℕ) := State k × Finset (Row k)

def block {k : ℕ} (S : Finset (Row k)) (B : State k) : Finset (Row k) :=
  S.filter (fun x => x B.1 = B.2)

def allStates {k : ℕ} (S : Finset (Row k)) : Finset (State k) :=
  S.biUnion (fun x => Finset.univ.image (fun j => (j, x j)))

def activeStates {k : ℕ} (S : Finset (Row k)) (ell : ℕ) : Finset (State k) :=
  (allStates S).filter (fun B => ell < (block S B).card)

def signature {k : ℕ} (S : Finset (Row k)) (ell : ℕ) (x : Row k) : Signature k :=
  fun j => if (j, x j) ∈ activeStates S ell then some (x j) else none

def restrictions {k : ℕ} (S C : Finset (Row k)) (ell : ℕ) : Finset (Signature k) :=
  C.image (signature S ell)

def componentCount {V Label : Type*} (T : SimpleGraph V) (label : V → Label)
    (state : Label) : ℕ :=
  Nat.card (T.induce {v | label v = state}).ConnectedComponent

def admits {k : ℕ} (S : Finset (Row k)) (ell : ℕ) (restricted : Bool) : Prop :=
  ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (label : Fin n → Row k),
    T.IsTree ∧
    (∀ row ∈ S, ∃ v, label v = row) ∧
    (∀ v j, (j, label v j) ∈ allStates S) ∧
    (restricted = true → ∀ v, label v ∈ S) ∧
    ∀ B ∈ allStates S, componentCount T (fun v => label v B.1) B.2 ≤ ell

def abstractAdmits {k : ℕ} (states : Finset (Signature k)) (ell : ℕ) : Prop :=
  ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (label : Fin n → Signature k),
    T.IsTree ∧
    (∀ row ∈ states, ∃ v, label v = row) ∧
    (∀ v j a, label v j = some a → ∃ row ∈ states, row j = some a) ∧
    ∀ j a, componentCount T (fun v => label v j) (some a) ≤ ell

def activeGraph {k : ℕ} (S : Finset (Row k)) (ell : ℕ) : SimpleGraph (Row k) :=
  SimpleGraph.fromRel (fun x y => ∃ B ∈ activeStates S ell, x ∈ block S B ∧ y ∈ block S B)

def edgeCopies {k : ℕ} (S : Finset (Row k)) (B : State k) : Finset (LabeledEdge k) :=
  ((block S B).powersetCard 2).image (fun e => (B, e))

def edgeGraph {k : ℕ} (F : Finset (LabeledEdge k)) : SimpleGraph (Row k) :=
  SimpleGraph.fromRel (fun x y => ∃ B, (B, ({x,y} : Finset (Row k))) ∈ F)

def needed {k : ℕ} (S : Finset (Row k)) (ell : ℕ) (B : State k) : ℕ :=
  (block S B).card - ell

def rankOf {k : ℕ} (S : Finset (Row k)) (F : Finset (LabeledEdge k)) : ℕ :=
  S.card - Nat.card ((edgeGraph F).induce (S : Set (Row k))).ConnectedComponent

def quotaForest {k : ℕ} (S : Finset (Row k)) (ell : ℕ) : Prop :=
  ∃ F : Finset (LabeledEdge k), F ⊆ (activeStates S ell).biUnion (edgeCopies S) ∧
    (∀ e ∈ F, ∀ f ∈ F, e.2 = f.2 → e=f) ∧ (edgeGraph F).IsAcyclic ∧
    ∀ B ∈ activeStates S ell, (F.filter (fun e => e.1=B)).card = needed S ell B

def saturated {k : ℕ} (S : Finset (Row k)) (ell b : ℕ) : Prop :=
  ((activeGraph S ell).induce (S : Set (Row k))).Connected ∧
  (∀ B ∈ activeStates S ell, (block S B).card = b) ∧
  ∀ x ∈ S, ∀ j, (j, x j) ∈ activeStates S ell

def latinRows : Finset (Row 3) :=
  (Finset.univ : Finset (Fin 3 × Fin 3)).image (fun (a,b) j =>
    if j = 0 then a.val else if j = 1 then b.val else (a.val + b.val) % 3)

end ActivePhylogeny
