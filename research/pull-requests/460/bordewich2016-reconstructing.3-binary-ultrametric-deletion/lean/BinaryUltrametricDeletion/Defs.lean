import Mathlib

/-!
# Exact vertex-cover reduction to positive binary ultrametric deletion

The two labels over vertex `i` are `u i = (i, true)` and `w i = (i, false)`.
All distances are natural numbers.  Dividing node labels by two gives the
usual real-valued height above the leaves; no edge of the witness tree has
zero length.  These are source-reviewed draft proofs, not compiled proofs.
-/

namespace BinaryUltrametricDeletion

abbrev Label (n : ℕ) := Fin n × Bool

def u {n : ℕ} (i : Fin n) : Label n := (i, true)

def w {n : ℕ} (i : Fin n) : Label n := (i, false)

/-- Twice the height at which different groups coalesce. -/
def crossHeight (n : ℕ) (i j : Fin n) : ℕ :=
  4 * n + max i.val j.val + 1

/-- The strictly binary hierarchy before graph edges lower selected entries. -/
def canonicalDistance (n : ℕ) (x y : Label n) : ℕ :=
  if x = y then 0 else if x.1 = y.1 then 4 * n
  else crossHeight n x.1 y.1

/-- Only the `u`--`u` entry belonging to a graph edge is lowered by one. -/
def reductionDistance {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x y : Label n) : ℕ :=
  if x.2 = true ∧ y.2 = true ∧ G.Adj x.1 y.1
  then canonicalDistance n x y - 1 else canonicalDistance n x y

/-- The strong triangle inequality on a retained taxon set. -/
def IsUltraOn {α : Type*} (d : α → α → ℕ) (S : Finset α) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, d x z ≤ max (d x y) (d y z)

/-- Three distinct leaves of a positive binary ultrametric tree are never equilateral. -/
def NoEquilateralOn {α : Type*} (d : α → α → ℕ) (S : Finset α) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → y ≠ z → x ≠ z →
    d x y ≠ d x z ∨ d x y ≠ d y z

def IsVertexCover {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) : Prop :=
  ∀ i j, G.Adj i j → i ∈ C ∨ j ∈ C

def IsIndependent {n : ℕ} (G : SimpleGraph (Fin n)) (I : Finset (Fin n)) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j

/-- Delete the `u` label, and keep the `w` label, at each covered vertex. -/
def coverDeletions {n : ℕ} (C : Finset (Fin n)) : Finset (Label n) :=
  C.image u

/-- Project an arbitrary deletion set onto the graph vertices it touches. -/
def deletionCover {n : ℕ} (K : Finset (Label n)) : Finset (Fin n) :=
  K.image Prod.fst

def retained {n : ℕ} (K : Finset (Label n)) : Finset (Label n) :=
  Finset.univ \ K

/-- The finite decision problem used for the exact combinatorial reduction. -/
def UltraDeletionAtMost {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : ℕ) : Prop :=
  ∃ K : Finset (Label n), K.card ≤ k ∧ IsUltraOn (reductionDistance G) (retained K)

def CoverAtMost {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∃ C : Finset (Fin n), C.card ≤ k ∧ IsVertexCover G C

end BinaryUltrametricDeletion
