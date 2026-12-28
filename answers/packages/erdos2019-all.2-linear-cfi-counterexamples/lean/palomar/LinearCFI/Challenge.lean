import Mathlib

/-! Independent challenge; only its fifteen target holes are intentional. -/

-- BEGIN SHARED DEFINITIONS
/-!
Literal uncoloured graphs for the linear counterexample family.

There are `m + 2` blocks and `m + 4` labelled leaves. Each block has exactly
ten actual vertices. Slots 0--3 are the four parity states, 4--5 the left
ports, 6--7 the right ports, and 8--9 the pendant parent and labelled leaf.
At the left end slot 5 is instead the extra labelled leaf; at the right end
slot 7 is instead the extra labelled leaf. These replacements include the
ordinary suppression of the corresponding unmarked port.
-/
namespace LinearCFI

abbrev Block (m : ℕ) := Fin (m + 2)
abbrev Vertex (m : ℕ) := Block m × Fin 10
abbrev Label (m : ℕ) := Block m ⊕ Bool

def first (m : ℕ) : Block m := ⟨0, by omega⟩
def last (m : ℕ) : Block m := ⟨m + 1, by omega⟩
def vertexAt {m : ℕ} (v : Block m) (s : Fin 10) : Vertex m := (v, s)
def isLeft {m : ℕ} (v : Block m) : Bool := decide (v.val = 0)
def isRight {m : ℕ} (v : Block m) : Bool := decide (v.val = m + 1)

def labelVertex {m : ℕ} : Label m → Vertex m
  | .inl v => vertexAt v 9
  | .inr false => vertexAt (first m) 5
  | .inr true => vertexAt (last m) 7

def leafParent {m : ℕ} : Label m → Vertex m
  | .inl v => vertexAt v 8
  | .inr false => vertexAt (first m) 4
  | .inr true => vertexAt (last m) 6

def IsLabel {m : ℕ} (u : Vertex m) : Prop := ∃ x : Label m, labelVertex x=u

instance {m : ℕ} (u : Vertex m) : Decidable (IsLabel u) :=
  by unfold IsLabel; infer_instance

def SameEdge (e f : Fin 10 × Fin 10) : Prop :=
  e = f ∨ e = (f.2, f.1)

/-- Twelve distinct undirected local edges, with no implicit gadget colours. -/
def localEdge (left right charge : Bool) : Fin 12 → Fin 10 × Fin 10 :=
  ![(0,4), (1,4), (if left then (2,3) else (2,5)),
    (if left then (4,5) else (3,5)),
    (if charge then (1,6) else (0,6)),
    (if charge then (2,6) else (3,6)),
    (if right then (if charge then (0,3) else (1,2))
      else (if charge then (0,7) else (1,7))),
    (if right then (6,7) else (if charge then (3,7) else (2,7))),
    (0,8), (2,8), (1,3), (8,9)]

instance (e f : Fin 10 × Fin 10) : Decidable (SameEdge e f) := by
  unfold SameEdge
  infer_instance

def LocalAdj (left right charge : Bool) (a b : Fin 10) : Prop :=
  ∃ e : Fin 12, SameEdge (a,b) (localEdge left right charge e)

instance localAdjDecidable (l r c : Bool) : DecidableRel (LocalAdj l r c) :=
  fun a b => by unfold LocalAdj; infer_instance

theorem local_symm : ∀ l r c a b, LocalAdj l r c a b → LocalAdj l r c b a := by
  decide

theorem local_irrefl : ∀ l r c a, ¬ LocalAdj l r c a a := by
  decide

def localGraph (l r c : Bool) : SimpleGraph (Fin 10) where
  Adj := LocalAdj l r c
  symm := ⟨local_symm l r c⟩
  loopless := ⟨local_irrefl l r c⟩

instance (l r c : Bool) : DecidableRel (localGraph l r c).Adj :=
  localAdjDecidable l r c

def Connector {m : ℕ} (u v : Vertex m) : Prop :=
  u.1.val + 1 = v.1.val ∧
    ((u.2 = 6 ∧ v.2 = 4) ∨ (u.2 = 7 ∧ v.2 = 5))

instance {m : ℕ} (u v : Vertex m) : Decidable (Connector u v) := by
  unfold Connector
  infer_instance

def Adj {m : ℕ} (charge : Block m → Bool) (u v : Vertex m) : Prop :=
  (u.1 = v.1 ∧ LocalAdj (isLeft u.1) (isRight u.1) (charge u.1) u.2 v.2) ∨
    Connector u v ∨ Connector v u

instance adjDecidable {m : ℕ} (charge : Block m → Bool) : DecidableRel (Adj charge) :=
  fun u v => by unfold Adj; infer_instance

theorem adj_symm {m : ℕ} (c : Block m → Bool) {u v : Vertex m}
    (h : Adj c u v) : Adj c v u := by
  rcases h with ⟨he,h⟩ | h | h
  · left
    refine ⟨he.symm, ?_⟩
    simpa only [he] using local_symm _ _ _ _ _ h
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

theorem adj_irrefl {m : ℕ} (c : Block m → Bool) (u : Vertex m) : ¬ Adj c u u := by
  rintro (⟨_,h⟩ | h | h)
  · exact local_irrefl _ _ _ _ h
  · have := h.1; omega
  · have := h.1; omega

def graph {m : ℕ} (charge : Block m → Bool) : SimpleGraph (Vertex m) where
  Adj := Adj charge
  symm := ⟨fun _ _ h => adj_symm charge h⟩
  loopless := ⟨adj_irrefl charge⟩

instance graphDecidable {m : ℕ} (charge : Block m → Bool) :
    DecidableRel (graph charge).Adj := adjDecidable charge

/-- Concrete certificate for a simple binary leaf-labelled network with a
single internal edge-biconnected blob. The bridge clause excludes internal
cut edges; it is proved from literal alternate paths for this family. -/
structure BinaryNetwork {m : ℕ} (c : Block m → Bool) : Prop where
  connected : (graph c).Connected
  labels_injective : Function.Injective (@labelVertex m)
  leaf_degree : ∀ x : Label m, (graph c).degree (labelVertex x)=1
  internal_degree : ∀ u : Vertex m, ¬ IsLabel u → (graph c).degree u=3
  bridges_pendant : ∀ u v : Vertex m, Adj c u v → (graph c).IsBridge s(u,v) →
    IsLabel u ∨ IsLabel v

def evenCharge (m : ℕ) : Block m → Bool := fun _ => false
def oddCharge (m : ℕ) : Block m → Bool := fun v => isRight v

/-- An unrestricted, label-preserving graph isomorphism. No block or port
preservation is imposed: these conclusions must be derived from adjacency. -/
structure LeafIso {m : ℕ} (c d : Block m → Bool) where
  index : Vertex m ≃ Vertex m
  adjacency : ∀ u v, Adj c u v ↔ Adj d (index u) (index v)
  labels : ∀ x : Label m, index (labelVertex x) = labelVertex x

def bxor (a b : Bool) : Bool := if a then !b else b

def middle (a z : Bool) : Fin 10 :=
  if a then (if z then 3 else 2) else (if z then 1 else 0)

/-- Explicit local permutation. A flipped boundary pair is allowed only when
that labelled leaf and its parent have both been removed from the card. -/
def permSlot (a b z : Bool) : Fin 10 → Fin 10 :=
  ![middle a z, middle a (!z), middle (!a) z, middle (!a) (!z),
    (if a then 5 else 4), (if a then 4 else 5),
    (if b then 7 else 6), (if b then 6 else 7),
    (if z then 9 else 8), (if z then 8 else 9)]

theorem permSlot_involutive : ∀ a b z s, permSlot a b z (permSlot a b z s) = s := by
  decide

def slotEquiv (a b z : Bool) : Equiv.Perm (Fin 10) where
  toFun := permSlot a b z
  invFun := permSlot a b z
  left_inv := permSlot_involutive a b z
  right_inv := permSlot_involutive a b z

/-- 0: no deletion; 1: left boundary leaf; 2: right boundary leaf;
3: the block's ordinary pendant leaf. -/
abbrev Kind := Fin 4

def erasedSlots : Kind → Finset (Fin 10) := ![∅, {4,5}, {6,7}, {8,9}]
def parentSlot : Kind → Fin 10 := ![0,4,6,8]

def LocalCardAdj (l r c : Bool) (k : Kind) (u v : Fin 10) : Prop :=
  u ≠ v ∧ u ∉ erasedSlots k ∧ v ∉ erasedSlots k ∧
    (LocalAdj l r c u v ∨
      (k ≠ 0 ∧ LocalAdj l r c u (parentSlot k) ∧ LocalAdj l r c (parentSlot k) v))

instance (l r c : Bool) (k : Kind) (u v : Fin 10) : Decidable (LocalCardAdj l r c k u v) := by
  unfold LocalCardAdj
  infer_instance

def ValidFlips (l r c d : Bool) (k : Kind) (a b z : Bool) : Prop :=
  d = bxor c (bxor a (bxor b z)) ∧
    (k = 1 → l = true) ∧ (k = 2 → r = true) ∧
    (l = true → k ≠ 1 → a = false) ∧
    (r = true → k ≠ 2 → b = false) ∧ (k ≠ 3 → z = false)

instance (l r c d : Bool) (k : Kind) (a b z : Bool) : Decidable (ValidFlips l r c d k a b z) := by
  unfold ValidFlips
  infer_instance

end LinearCFI

namespace LinearCFI
variable {m : ℕ}

def Survives (x : Label m) (v : Vertex m) : Prop :=
  v ≠ labelVertex x ∧ v ≠ leafParent x

abbrev CardVertex (m : ℕ) (x : Label m) := {v : Vertex m // Survives x v}

/-- Literal leaf removal followed by suppression of its degree-three parent.
The surviving parent-neighbours gain the new edge. A separate theorem proves
that this edge was absent, so no parallel-edge merging is taking place. -/
def CardAdj (c : Block m → Bool) (x : Label m) (u v : CardVertex m x) : Prop :=
  u ≠ v ∧ (Adj c u.1 v.1 ∨ (Adj c u.1 (leafParent x) ∧ Adj c (leafParent x) v.1))

structure CardIso (c d : Block m → Bool) (x : Label m) where
  index : CardVertex m x ≃ CardVertex m x
  adjacency : ∀ u v, CardAdj c x u v ↔ CardAdj d x (index u) (index v)
  labels : ∀ y (hy : Survives x (labelVertex y)),
    index ⟨labelVertex y,hy⟩ = ⟨labelVertex y,hy⟩

end LinearCFI
-- END SHARED DEFINITIONS

namespace LinearCFIChallenge
open LinearCFI
open scoped BigOperators
variable {m : ℕ}

theorem graph_connected (c : Block m → Bool) : (graph c).Connected := by
  sorry

theorem internal_edge_bypass (c : Block m → Bool) (u w : Vertex m)
    (hadj : Adj c u w) (hu : ¬ IsLabel u) (hw : ¬ IsLabel w) :
    ((graph c).deleteEdges {s(u,w)}).Reachable u w := by
  sorry

theorem degree_by_label (c : Block m → Bool) (u : Vertex m) :
    (graph c).degree u = if IsLabel u then 1 else 3 := by
  sorry

theorem vertex_count (m : ℕ) : Fintype.card (Vertex m)=10*m+20 := by
  sorry

theorem label_count (m : ℕ) : Fintype.card (Label m)=m+4 := by
  sorry

theorem edge_count (c : Block m → Bool) : (graph c).edgeFinset.card=14*m+26 := by
  sorry

theorem linear_excess (c : Block m → Bool) :
    (graph c).edgeFinset.card - Fintype.card (Vertex m)=4*(m+4)-10 := by
  sorry

theorem local_card_switch : ∀ l r c d k a b z,
    ValidFlips l r c d k a b z → ∀ u v,
      LocalCardAdj l r c k u v ↔
        LocalCardAdj l r d k (permSlot a b z u) (permSlot a b z v) := by
  sorry

theorem suppressed_edge_is_new (c : Block m → Bool) (x : Label m)
    (u v : CardVertex m x) (huv : u≠v)
    (hu : Adj c u.1 (leafParent x)) (hv : Adj c (leafParent x) v.1) :
    ¬ Adj c u.1 v.1 := by
  sorry

theorem all_leaf_cards_isomorphic (m : ℕ) :
    ∀ x : Label m, Nonempty (CardIso (evenCharge m) (oddCharge m) x) := by
  sorry

theorem no_leaf_iso (m : ℕ) :
    ¬ Nonempty (LeafIso (evenCharge m) (oddCharge m)) := by
  sorry

theorem binary_network (c : Block m → Bool) : BinaryNetwork c := by
  sorry

theorem other_label_survives (x y : Label m) (hxy : y≠x) :
    Survives x (labelVertex y) := by
  sorry

theorem linear_counterexamples (m : ℕ) :
    BinaryNetwork (evenCharge m) ∧ BinaryNetwork (oddCharge m) ∧
    ¬ Nonempty (LeafIso (evenCharge m) (oddCharge m)) ∧
    (∀ x : Label m, Nonempty (CardIso (evenCharge m) (oddCharge m) x)) ∧
    Fintype.card (Label m)=m+4 ∧ Fintype.card (Vertex m)=10*m+20 ∧
    (graph (evenCharge m)).edgeFinset.card=14*m+26 ∧
    (graph (oddCharge m)).edgeFinset.card=14*m+26 := by
  sorry

theorem every_leaf_count (r : ℕ) (hr : 4≤r) :
    ∃ m : ℕ, Fintype.card (Label m)=r ∧
      BinaryNetwork (evenCharge m) ∧ BinaryNetwork (oddCharge m) ∧
      ¬ Nonempty (LeafIso (evenCharge m) (oddCharge m)) ∧
      (∀ x : Label m, Nonempty (CardIso (evenCharge m) (oddCharge m) x)) ∧
      Fintype.card (Vertex m)=10*r-20 ∧
      (graph (evenCharge m)).edgeFinset.card=14*r-30 ∧
      (graph (oddCharge m)).edgeFinset.card=14*r-30 ∧
      (graph (evenCharge m)).edgeFinset.card-Fintype.card (Vertex m)=4*r-10 ∧
      (graph (oddCharge m)).edgeFinset.card-Fintype.card (Vertex m)=4*r-10 := by
  sorry

end LinearCFIChallenge
