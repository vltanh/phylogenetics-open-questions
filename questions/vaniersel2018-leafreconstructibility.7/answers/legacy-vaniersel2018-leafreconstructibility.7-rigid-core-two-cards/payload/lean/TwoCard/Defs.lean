import Mathlib

/-! Finite graph coordinates for raw leaf deletion.

An ordinary undirected edge contributes one to each off-diagonal arc;
a loop contributes two to its diagonal arc. Thus row sums are degrees,
and adding a suppression edge retains parallel-edge multiplicity.
Integer coordinates permit literal subtraction in insertion formulas;
nonnegativity is an explicit graph hypothesis, never implicit truncation.
-/

namespace TwoCard

structure Graph where
  vertices : Finset ℕ
  arc : ℕ → ℕ → ℤ

@[ext] theorem Graph.ext {G H : Graph} (hv : G.vertices = H.vertices)
    (ha : ∀ u v, G.arc u v = H.arc u v) : G = H := by
  cases G with
  | mk vg ag =>
    cases H with
    | mk vh ah =>
      dsimp at hv ha
      cases hv
      have hfun : ag = ah := funext fun u => funext fun v => ha u v
      cases hfun
      rfl

def Supported (G : Graph) : Prop :=
  ∀ u v, u ∉ G.vertices ∨ v ∉ G.vertices → G.arc u v = 0

def Symmetric (G : Graph) : Prop := ∀ u v, G.arc u v = G.arc v u

def Nonnegative (G : Graph) : Prop := ∀ u v, 0 ≤ G.arc u v

def Simple (G : Graph) : Prop :=
  Supported G ∧ Symmetric G ∧
    (∀ u v, 0 ≤ G.arc u v ∧ G.arc u v ≤ 1) ∧
    (∀ u, G.arc u u = 0)

def degree (G : Graph) (u : ℕ) : ℤ := ∑ v ∈ G.vertices, G.arc u v

def delta (u v : ℕ) : ℤ := if u = v then 1 else 0

def edge (a b u v : ℕ) : ℤ := delta u a * delta v b + delta u b * delta v a

def Fresh (G : Graph) (x : ℕ) : Prop := x ∉ G.vertices

def erase (G : Graph) (S : Finset ℕ) : Graph where
  vertices := G.vertices \ S
  arc u v := if u ∈ S ∨ v ∈ S then 0 else G.arc u v

def insertEdge (C : Graph) (a b p x : ℕ) : Graph where
  vertices := C.vertices ∪ {p, x}
  arc u v := C.arc u v - edge a b u v + edge a p u v + edge p b u v + edge p x u v

def attach (C : Graph) (p x : ℕ) : Graph where
  vertices := insert x C.vertices
  arc u v := C.arc u v + edge p x u v

def rawCard (G : Graph) (x p a b : ℕ) : Graph where
  vertices := (G.vertices.erase x).erase p
  arc u v := (erase G {x, p}).arc u v + edge a b u v

def Leaf (G : Graph) (x p : ℕ) : Prop :=
  x ∈ G.vertices ∧ p ∈ G.vertices ∧ x ≠ p ∧
    ∀ v, G.arc x v = delta v p

/-- Literal primitive neighbourhood, equivalent to degree three in a simple graph. -/
def Triple (G : Graph) (p x a b : ℕ) : Prop :=
  [p, x, a, b].Nodup ∧ {x, a, b} ⊆ G.vertices ∧
    ∀ v, G.arc p v = delta v x + delta v a + delta v b

/-- A binary leaf deletion records only incidences and its raw multigraph card. -/
structure LeafDeletion (G : Graph) (x : ℕ) (C : Graph) where
  parent : ℕ
  left : ℕ
  right : ℕ
  leaf : Leaf G x parent
  triple : Triple G parent x left right
  card : C = rawCard G x parent left right

def mark {G C : Graph} {x : ℕ} (d : LeafDeletion G x C) : Finset ℕ :=
  {d.left, d.right}

/-- Both raw leaf-card rules. Retention is permitted precisely when the
parent has degree at least four; no edge simplification is performed. -/
inductive LeafCard (G : Graph) (x : ℕ) (C : Graph)
  | suppressed (deletion : LeafDeletion G x C)
  | retained (parent : ℕ) (leaf : Leaf G x parent)
      (high_degree : 4 ≤ degree G parent) (card : C = erase G {x})

/-- Explicit finite-vertex graph isomorphism; unused natural names do not matter. -/
structure Iso (X : Finset ℕ) (G H : Graph) where
  toFun : ℕ → ℕ
  invFun : ℕ → ℕ
  map_vertex : ∀ v ∈ G.vertices, toFun v ∈ H.vertices
  inv_vertex : ∀ v ∈ H.vertices, invFun v ∈ G.vertices
  left_inv : ∀ v ∈ G.vertices, invFun (toFun v) = v
  right_inv : ∀ v ∈ H.vertices, toFun (invFun v) = v
  map_arc : ∀ u ∈ G.vertices, ∀ v ∈ G.vertices,
    H.arc (toFun u) (toFun v) = G.arc u v
  fix : ∀ x ∈ X, toFun x = x
  inv_fix : ∀ x ∈ X, invFun x = x

def Equivalent (X : Finset ℕ) (G H : Graph) : Prop := Nonempty (Iso X G H)

def Rigid (X : Finset ℕ) (C : Graph) : Prop :=
  ∀ f : Iso X C C, ∀ v ∈ C.vertices, f.toFun v = v

/-- Independent insertions into two different simple-core edges. -/
def separated (C : Graph) (a b c d p q x y : ℕ) : Graph :=
  insertEdge (insertEdge C a b p x) c d q y

/-- Two consecutive parents on one core edge, in the displayed order. -/
def chain (C : Graph) (a b p q x y : ℕ) : Graph where
  vertices := C.vertices ∪ {p, q, x, y}
  arc u v := C.arc u v - edge a b u v + edge a p u v + edge p q u v +
    edge q b u v + edge p x u v + edge q y u v

/-- A binary cherry attached to the middle of a core edge. -/
def cherry (C : Graph) (a b p q x y : ℕ) : Graph where
  vertices := C.vertices ∪ {p, q, x, y}
  arc u v := C.arc u v - edge a b u v + edge a q u v + edge q b u v +
    edge q p u v + edge p x u v + edge p y u v

/-- Size-free fourth completion: one degree-four parent for both leaves. -/
def fan (C : Graph) (a b p x y : ℕ) : Graph where
  vertices := C.vertices ∪ {p, x, y}
  arc u v := C.arc u v - edge a b u v + edge a p u v + edge p b u v +
    edge p x u v + edge p y u v

structure EdgeInsertion (C : Graph) (a b p x : ℕ) : Prop where
  a_mem : a ∈ C.vertices
  b_mem : b ∈ C.vertices
  edge_present : C.arc a b = 1
  ends_ne : a ≠ b
  p_fresh : p ∉ C.vertices
  x_fresh : x ∉ C.vertices
  px_ne : p ≠ x

structure TwoInsertions (C : Graph) (a b c d p q x y : ℕ) : Prop where
  first : EdgeInsertion C a b p x
  second : EdgeInsertion C c d q y
  fresh_nodup : [p, q, x, y].Nodup
  edges_ne : ({a, b} : Finset ℕ) ≠ {c, d}

end TwoCard
