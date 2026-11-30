module

public import Mathlib

/-! Independent challenge. Only Mathlib is imported.
The holes below are intentional Palomar challenge goals, not library proofs.
Tree-median necessity is an explicit parameter of the conditional target.
No construction of a phylogenetic tree is replaced by a numerical definition. -/

@[expose] public section

-- BEGIN SHARED DEFINITIONS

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


namespace TripletRealization

def edges8 : List (ℕ × ℕ) := [(0, 1), (0, 3), (0, 4), (0, 7), (1, 2), (1, 4), (1, 5), (2, 3), (2, 5), (2, 6), (3, 6), (3, 7)]

def graph8 : Graph 8 := graphOfEdges 8 edges8

def triangles8 : Finset (Triple 8) := {(0, 1, 4), (0, 3, 7), (1, 2, 5), (2, 3, 6)}

def certificate8 : DeletionCertificate 8 :=
  certificateOfLists 8 (by decide)
    [1, 0, 0, 0, 0, 0, 0, 0]
    [[0, 1, 1, 2, 1, 1, 2, 3], [0, 1, 3, 0, 0, 2, 3, 0], [0, 0, 2, 0, 0, 1, 3, 0], [0, 0, 1, 3, 0, 1, 2, 0], [0, 0, 1, 0, 4, 1, 3, 0], [0, 0, 1, 0, 0, 5, 3, 0], [0, 0, 1, 0, 0, 1, 6, 0], [0, 0, 1, 0, 0, 1, 3, 7]]
    [[8, 0, 1, 2, 1, 1, 2, 3], [0, 8, 2, 1, 1, 3, 2, 1], [0, 1, 8, 1, 1, 2, 2, 1], [0, 1, 2, 8, 1, 2, 3, 1], [0, 1, 2, 1, 8, 2, 2, 1], [0, 1, 2, 1, 1, 8, 2, 1], [0, 1, 2, 1, 1, 2, 8, 1], [0, 1, 2, 1, 1, 2, 2, 8]]

def edges21 : List (ℕ × ℕ) := [(0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14), (0, 15), (0, 16), (0, 17), (0, 20), (1, 6), (1, 7), (1, 8), (1, 12), (1, 13), (1, 14), (1, 15), (1, 16), (1, 18), (1, 19), (2, 5), (2, 7), (2, 8), (2, 10), (2, 11), (2, 14), (3, 5), (3, 6), (3, 8), (3, 9), (3, 11), (3, 13), (4, 5), (4, 6), (4, 7), (4, 9), (4, 10), (4, 12), (5, 12), (5, 13), (5, 14), (6, 10), (6, 11), (6, 14), (7, 9), (7, 11), (7, 13), (8, 9), (8, 10), (8, 12), (9, 14), (10, 13), (11, 12), (15, 17), (15, 18), (16, 19), (16, 20)]

def graph21 : Graph 21 := graphOfEdges 21 edges21

def triangles21 : Finset (Triple 21) := {(0, 9, 14), (0, 10, 13), (0, 11, 12), (0, 15, 17), (0, 16, 20), (1, 6, 14), (1, 7, 13), (1, 8, 12), (1, 15, 18), (1, 16, 19), (2, 5, 14), (2, 7, 11), (2, 8, 10), (3, 5, 13), (3, 6, 11), (3, 8, 9), (4, 5, 12), (4, 6, 10), (4, 7, 9)}

def certificate21 : DeletionCertificate 21 :=
  certificateOfLists 21 (by decide)
    [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    [[0, 1, 7, 6, 6, 12, 1, 1, 1, 7, 6, 6, 1, 1, 1, 1, 1, 15, 1, 1, 16], [0, 1, 10, 9, 9, 12, 10, 9, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 16, 0], [0, 12, 2, 9, 9, 12, 10, 9, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 16, 0], [0, 12, 10, 3, 9, 12, 10, 9, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 16, 0], [0, 12, 10, 9, 4, 12, 10, 9, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 16, 0], [0, 12, 10, 9, 9, 5, 10, 9, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 16, 0], [0, 12, 10, 9, 9, 12, 6, 9, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 16, 0], [0, 12, 10, 9, 9, 12, 10, 7, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 16, 0], [0, 12, 10, 9, 9, 12, 10, 9, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 16, 0], [0, 12, 10, 11, 10, 12, 10, 11, 10, 9, 0, 0, 0, 0, 0, 0, 0, 0, 15, 16, 0], [0, 12, 11, 9, 9, 12, 11, 9, 9, 0, 10, 0, 0, 0, 0, 0, 0, 0, 15, 16, 0], [0, 12, 10, 9, 9, 12, 10, 9, 9, 0, 0, 11, 0, 0, 0, 0, 0, 0, 15, 16, 0], [0, 13, 10, 9, 9, 13, 10, 9, 9, 0, 0, 0, 12, 0, 0, 0, 0, 0, 15, 16, 0], [0, 12, 10, 9, 9, 12, 10, 9, 9, 0, 0, 0, 0, 13, 0, 0, 0, 0, 15, 16, 0], [0, 12, 10, 9, 9, 12, 10, 9, 9, 0, 0, 0, 0, 0, 14, 0, 0, 0, 15, 16, 0], [0, 12, 10, 9, 9, 12, 10, 9, 9, 0, 0, 0, 0, 0, 0, 15, 0, 0, 1, 16, 0], [0, 12, 10, 9, 9, 12, 10, 9, 9, 0, 0, 0, 0, 0, 0, 0, 16, 0, 15, 1, 0], [0, 12, 10, 9, 9, 12, 10, 9, 9, 0, 0, 0, 0, 0, 0, 0, 0, 17, 15, 16, 0], [0, 12, 10, 9, 9, 12, 10, 9, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 16, 0], [0, 12, 10, 9, 9, 12, 10, 9, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 19, 0], [0, 12, 10, 9, 9, 12, 10, 9, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 16, 20]]
    [[21, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 1, 1, 1, 1, 1, 2, 1, 1, 2], [0, 21, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1], [0, 2, 21, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1], [0, 2, 2, 21, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1], [0, 2, 2, 2, 21, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1], [0, 2, 2, 2, 2, 21, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1], [0, 2, 2, 2, 2, 2, 21, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1], [0, 2, 2, 2, 2, 2, 2, 21, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1], [0, 2, 2, 2, 2, 2, 2, 2, 21, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1], [0, 2, 2, 2, 2, 2, 2, 2, 2, 21, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1], [0, 2, 2, 2, 2, 2, 2, 2, 2, 1, 21, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1], [0, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 21, 1, 1, 1, 1, 1, 1, 2, 2, 1], [0, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 21, 1, 1, 1, 1, 1, 2, 2, 1], [0, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 21, 1, 1, 1, 1, 2, 2, 1], [0, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 21, 1, 1, 1, 2, 2, 1], [0, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 21, 1, 1, 3, 2, 1], [0, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 21, 1, 2, 3, 1], [0, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 21, 2, 2, 1], [0, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 21, 2, 1], [0, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 21, 1], [0, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 21]]

def obstruction21 : Finset (Triple 21) := {(0, 9, 14), (0, 10, 13), (0, 11, 12), (1, 6, 14), (1, 7, 13), (1, 8, 12), (2, 5, 14), (2, 7, 11), (2, 8, 10), (3, 5, 13), (3, 6, 11), (3, 8, 9), (4, 5, 12), (4, 6, 10), (4, 7, 9)}

end TripletRealization
-- END SHARED DEFINITIONS

namespace TripletRealizationChallenge

open TripletRealization
open scoped BigOperators

theorem certificate_twoConnected {n : ℕ} {G : Graph n}
    (hn : 3 ≤ n) (hs : Simple G) {c : DeletionCertificate n}
    (hc : CertificateValid G c) : TwoConnected G := by
  sorry

theorem shape_count (T : BinaryShape) : T.inner + 1 = T.leaves := by
  sorry

theorem no_cover_by_cardinality {n : ℕ} {G : Graph n}
    (hcount : (triangles G).card + 2 < n) (T : BinaryShape)
    (hsize : T.leaves + 1 = n)
    (median : {t // t ∈ triangles G} → Fin T.inner) :
    ¬ Function.Surjective median := by
  sorry

theorem no_local_injection {n : ℕ} (F : Finset (Triple n))
    (hbad : (unionVertices F).card < F.card + 2)
    (T : BinaryShape) (hsize : T.leaves + 1 = (unionVertices F).card)
    (median : {t // t ∈ F} → Fin T.inner) :
    ¬ Function.Injective median := by
  sorry

theorem hall_iff_pair_deleted {n : ℕ} {G : Graph n}
    {C : Finset (Triple n)} (hC : C ⊆ triangles G) :
    HallSurplusTwo C ↔ PairDeletedHall C := by
  sorry

theorem decomposition_count {m q e : ℕ} {sizes : Fin m → ℕ}
    (hsize : ∀ i, 2 ≤ sizes i)
    (hq : q = ∑ i, (sizes i - 2))
    (he : e = ∑ i, (2 * sizes i - 3)) :
    e = 2 * q + m := by
  sorry

theorem necklace_count_gap (m : ℕ) (hm : 4 ≤ m) :
    m + 2 < 2 * m ∧ 3 * m ≠ 2 * (2 * m) - 4 + m := by
  sorry

theorem eight_vertex_obstruction :
    Simple graph8 ∧ TwoConnected graph8 ∧ TriangularDecomposition graph8 ∧
    ∀ T : BinaryShape, T.leaves + 1 = 8 →
      ∀ median : {t // t ∈ triangles graph8} → Fin T.inner,
        ¬ Function.Surjective median := by
  sorry

theorem repaired_count_obstruction :
    Simple graph21 ∧ TwoConnected graph21 ∧ TriangularDecomposition graph21 ∧
    (triangles graph21).card = 21 - 2 ∧
    ¬ HallSurplusTwo (triangles graph21) := by
  sorry

theorem repaired_local_capacity :
    ∀ T : BinaryShape, T.leaves + 1 = 15 →
      ∀ median : {t // t ∈ obstruction21} → Fin T.inner,
        ¬ Function.Injective median := by
  sorry

theorem repaired_no_realization (R : Graph 21 → Prop)
    (hmedian : MedianHallPrinciple R) : ¬ R graph21 := by
  sorry

theorem repaired_matching_obstruction :
    ¬ PairDeletedHall (triangles graph21) := by
  sorry

end TripletRealizationChallenge
