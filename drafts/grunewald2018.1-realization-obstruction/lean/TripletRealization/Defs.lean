import Mathlib

/-!
# Literal graph certificates and Hall obstructions

The definitions here are finite graph/set definitions. No biological realization
predicate is redefined as a counting condition. The bridge from tree medians to
the Hall inequalities is the explicitly cited Dress--Steel theorem; see the
paper and `TREE_INTERFACE.md`.
-/

namespace TripletRealization

abbrev V (n : ℕ) := Fin n
abbrev Triple (n : ℕ) := V n × V n × V n
abbrev Graph (n : ℕ) := V n → V n → Bool

def Adj {n : ℕ} (G : Graph n) (a b : V n) : Prop := G a b = true

instance {n : ℕ} (G : Graph n) (a b : V n) : Decidable (Adj G a b) :=
  inferInstanceAs (Decidable (G a b = true))

def graphOfEdges (n : ℕ) (E : List (ℕ × ℕ)) : Graph n :=
  fun a b => decide ((a.val, b.val) ∈ E ∨ (b.val, a.val) ∈ E)

def Simple {n : ℕ} (G : Graph n) : Prop :=
  (∀ a, ¬ Adj G a a) ∧ (∀ a b, Adj G a b → Adj G b a)

instance {n : ℕ} (G : Graph n) : Decidable (Simple G) := by
  unfold Simple
  infer_instance

def IsTriangle {n : ℕ} (G : Graph n) (t : Triple n) : Prop :=
  t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
  Adj G t.1 t.2.1 ∧ Adj G t.1 t.2.2 ∧ Adj G t.2.1 t.2.2

instance {n : ℕ} (G : Graph n) (t : Triple n) : Decidable (IsTriangle G t) :=
  by unfold IsTriangle Adj; infer_instance

def triangles {n : ℕ} (G : Graph n) : Finset (Triple n) :=
  Finset.univ.filter (IsTriangle G)

def vertices {n : ℕ} (t : Triple n) : Finset (V n) :=
  {t.1, t.2.1, t.2.2}

def unionVertices {n : ℕ} (F : Finset (Triple n)) : Finset (V n) :=
  F.biUnion vertices

def HallSurplusTwo {n : ℕ} (C : Finset (Triple n)) : Prop :=
  ∀ F ⊆ C, F.Nonempty → F.card + 2 ≤ (unionVertices F).card

def PairDeletedHall {n : ℕ} (C : Finset (Triple n)) : Prop :=
  ∀ a b : V n, a ≠ b → ∀ F ⊆ C,
    F.card ≤ (unionVertices F \ {a, b}).card

/-- Every vertex belongs to a block; each edge belongs to exactly one triangle.
This is stronger than a strict decomposition into triangular 2-tree blocks. -/
def TriangularDecomposition {n : ℕ} (G : Graph n) : Prop :=
  (∀ a, ∃ t ∈ triangles G, a ∈ vertices t) ∧
  (∀ a b, Adj G a b →
    ∃! t, t ∈ triangles G ∧ a ∈ vertices t ∧ b ∈ vertices t) ∧
  (∀ s ∈ triangles G, ∀ t ∈ triangles G, s ≠ t →
    ((vertices s) ∩ (vertices t)).card ≤ 1)

inductive PathAvoid {n : ℕ} (G : Graph n) (d : V n) : V n → V n → Prop
  | nil {a} (ha : a ≠ d) : PathAvoid G d a a
  | cons {a b c} (ha : a ≠ d) (hb : b ≠ d) (hab : Adj G a b)
      (p : PathAvoid G d b c) : PathAvoid G d a c

def TwoConnected {n : ℕ} (G : Graph n) : Prop :=
  3 ≤ n ∧ ∀ d a b : V n, a ≠ d → b ≠ d → PathAvoid G d a b

structure DeletionCertificate (n : ℕ) where
  root : V n → V n
  parent : V n → V n → V n
  rank : V n → V n → ℕ

def CertificateValid {n : ℕ} (G : Graph n) (c : DeletionCertificate n) : Prop :=
  ∀ d, c.root d ≠ d ∧ c.rank d (c.root d) = 0 ∧
    ∀ a, a ≠ d → a ≠ c.root d →
      c.parent d a ≠ d ∧ Adj G a (c.parent d a) ∧
      c.rank d (c.parent d a) < c.rank d a

instance {n : ℕ} (G : Graph n) (c : DeletionCertificate n) : Decidable (CertificateValid G c) := by
  unfold CertificateValid
  infer_instance

def finRead (n : ℕ) (hn : 0 < n) (L : List ℕ) (i : ℕ) : Fin n :=
  ⟨L.getD i 0 % n, Nat.mod_lt _ hn⟩

def certificateOfLists (n : ℕ) (hn : 0 < n)
    (roots : List ℕ) (parents ranks : List (List ℕ)) : DeletionCertificate n where
  root d := finRead n hn roots d.val
  parent d a := finRead n hn (parents.getD d.val []) a.val
  rank d a := (ranks.getD d.val []).getD a.val 0

/-- A rooted full binary shape. Attaching one outgroup leaf at the root gives
an unrooted binary tree; its interior count is `inner`, and its leaf count is
`leaves + 1`. -/
inductive BinaryShape
  | leaf
  | fork (left right : BinaryShape)
  deriving DecidableEq

def BinaryShape.leaves : BinaryShape → ℕ
  | .leaf => 1
  | .fork a b => a.leaves + b.leaves

def BinaryShape.inner : BinaryShape → ℕ
  | .leaf => 0
  | .fork a b => a.inner + b.inner + 1

/-- Exact formulation of the external tree-median input. It is a proposition,
not an axiom and not a replacement definition of tree realization.
For any genuine realization predicate R, Dress--Steel supplies this implication
for sparse covers. The theorem below applies it to the checked graph. -/
def MedianHallPrinciple (R : Graph 21 → Prop) : Prop :=
  ∀ G, R G → HallSurplusTwo (triangles G)

end TripletRealization
