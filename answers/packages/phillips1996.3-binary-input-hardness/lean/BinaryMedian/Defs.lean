module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace BinaryMedian

abbrev Cluster (α : Type) := Finset α

def compatible {α : Type} [DecidableEq α] (a b : Cluster α) : Prop :=
  Disjoint a b ∨ a ⊆ b ∨ b ⊆ a

def hierarchy {α : Type} [DecidableEq α] (C : Finset (Cluster α)) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, compatible a b

inductive Binary (α : Type)
  | leaf : α → Binary α
  | join : Binary α → Binary α → Binary α
  deriving DecidableEq

def leaves {α : Type} : Binary α → List α
  | .leaf x => [x]
  | .join left right => leaves left ++ leaves right

def binaryClades {α : Type} [DecidableEq α] : Binary α → Finset (Cluster α)
  | .leaf _ => ∅
  | .join left right =>
    insert ((leaves left).toFinset ∪ (leaves right).toFinset) (binaryClades left ∪ binaryClades right)

def properClades {α : Type} [DecidableEq α] (tree : Binary α) : Finset (Cluster α) :=
  (binaryClades tree).erase (leaves tree).toFinset

def isFull {α : Type} [Fintype α] [DecidableEq α] (t : Binary α) : Prop :=
  (leaves t).Nodup ∧ (leaves t).toFinset = Finset.univ

structure Graph (n m : ℕ) where
  endpoints : Fin m → Fin n × Fin n
  distinct : ∀ e, (endpoints e).1 ≠ (endpoints e).2
  unique : ∀ e f, endpoints e = endpoints f ∨ endpoints e = (endpoints f).swap → e = f

def adjacent {n m : ℕ} (g : Graph n m) (a b : Fin n) : Prop :=
  ∃ e, g.endpoints e = (a, b) ∨ g.endpoints e = (b, a)

def independent {n m : ℕ} (g : Graph n m) (I : Finset (Fin n)) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, ¬ adjacent g a b

noncomputable def independence {n m : ℕ} (g : Graph n m) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Finset (Fin n))).filter (independent g)).sup Finset.card

def Colored {n m k : ℕ} (g : Graph n m) (color : Fin n → Fin k) : Prop :=
  ∀ u v, adjacent g u v → color u ≠ color v

def pathNode {n m : ℕ} (g : Graph n m) (e : Fin m) (s : Fin 4) : Fin (n + 2*m) :=
  if h : s.val = 0 then
    ⟨(g.endpoints e).1.val, by have := (g.endpoints e).1.isLt; omega⟩
  else if h' : s.val = 3 then
    ⟨(g.endpoints e).2.val, by have := (g.endpoints e).2.isLt; omega⟩
  else
    ⟨n + 2 * e.val + (s.val - 1), by have := e.isLt; have := s.isLt; omega⟩

def replacedEdge {n m : ℕ} (g : Graph n m) (e : Fin m) (j : Fin 3) :
    Fin (n + 2*m) × Fin (n + 2*m) :=
  (pathNode g e ⟨j.val, by have := j.isLt; omega⟩,
    pathNode g e ⟨j.val + 1, by have := j.isLt; omega⟩)

def incidence {n m : ℕ} (g : Graph n m) (v : Fin n) : Finset (Fin m) :=
  Finset.univ.filter fun e => v = (g.endpoints e).1 ∨ v = (g.endpoints e).2

abbrev Group (n k : ℕ) := Fin (n+k)

def vertexGroup {n k : ℕ} (v : Fin n) : Group n k := Fin.castLE (by omega) v

def frameGroup {n k : ℕ} (i : Fin k) : Group n k :=
  ⟨n+i.val, by have := i.isLt; omega⟩

def width {n m k : ℕ} (g : Graph n m) (z : Group n k) : ℕ :=
  if h : z.val < n then (incidence g ⟨z.val, h⟩).card + 1 else 2*n+m+k

abbrev Taxon {n m : ℕ} (g : Graph n m) (k : ℕ) :=
  (Fin n ⊕ Fin m) ⊕ (Σ z : Group n k, Fin (width g z + 2))

def owner {n k : ℕ} (color : Fin n → Fin k) (z : Group n k) : Fin k :=
  if h : z.val < n then color ⟨z.val, h⟩
  else ⟨z.val - n, by have := z.isLt; omega⟩

def block {n m k : ℕ} (g : Graph n m) (z : Group n k) : Cluster (Taxon g k) :=
  Finset.univ.image fun i => Sum.inr ⟨z, i⟩

def core {n m k : ℕ} (g : Graph n m) (v : Fin n) : Cluster (Taxon g k) :=
  insert (.inl (.inl v))
    ((incidence g v).image (fun e => .inl (.inr e)) ∪ block g (vertexGroup v))

def anchor {n m k : ℕ} (g : Graph n m) (z : Group n k) (j : ℕ) : Cluster (Taxon g k) :=
  ((Finset.univ : Finset (Fin (width g z+2))).filter fun i => i.val < j+2).image
    (fun i => Sum.inr ⟨z, i⟩)

def tail {n m k : ℕ} (g : Graph n m) (z : Group n k) (j : ℕ) : Cluster (Taxon g k) :=
  ((Finset.univ : Finset (Fin (width g z+2))).filter fun i => 0 < i.val ∧ i.val < j+2).image
    (fun i => Sum.inr ⟨z, i⟩)

def anchors {n m k : ℕ} (g : Graph n m) (z : Group n k) : Finset (Cluster (Taxon g k)) :=
  (Finset.range (width g z + 1)).image (anchor g z)

def tails {n m k : ℕ} (g : Graph n m) (z : Group n k) : Finset (Cluster (Taxon g k)) :=
  (Finset.Icc 1 (width g z)).image (tail g z)

def everyAnchor {n m k : ℕ} (g : Graph n m) : Finset (Cluster (Taxon g k)) :=
  (Finset.univ : Finset (Group n k)).biUnion (anchors g)

def cores {n m k : ℕ} (g : Graph n m) : Finset (Cluster (Taxon g k)) :=
  Finset.univ.image (fun v => core (k := k) g v)

abbrev Profile (α : Type) (k : ℕ) := Fin k → Binary α

def supportWeight {α : Type} [DecidableEq α] {k : ℕ} (P : Profile α k) (A : Cluster α) : ℕ :=
  ((Finset.univ : Finset (Fin k)).filter (fun i => A ∈ properClades (P i))).card

def candidates {α : Type} [DecidableEq α] {k : ℕ} (P : Profile α k) : Finset (Cluster α) :=
  (Finset.univ : Finset (Fin k)).biUnion (fun i => properClades (P i))

def value {α : Type} [DecidableEq α] {k : ℕ} (P : Profile α k)
    (C : Finset (Cluster α)) : ℕ :=
  ∑ A ∈ C, if supportWeight P A = k then 0 else supportWeight P A

noncomputable def optimum {α : Type} [DecidableEq α] {k : ℕ} (P : Profile α k) : ℕ := by
  classical
  exact (((candidates P).powerset).filter hierarchy).sup (value P)

structure Realization {n m k : ℕ} (g : Graph n m) (color : Fin n → Fin k)
    (P : Profile (Taxon g k) k) (J : Group n k → Finset (Cluster (Taxon g k))) : Prop where
  full : ∀ i, isFull (P i)
  distinct : ∀ i j, i ≠ j → properClades (P i) ≠ properClades (P j)
  splits : candidates P = cores g ∪
    ((Finset.univ : Finset (Group n k)).biUnion fun z => anchors g z ∪ tails g z ∪ J z)
  coreSupport : ∀ a ∈ cores g, supportWeight P a = 1
  anchorSupport : ∀ z a, a ∈ anchors g z →
    ∀ i, a ∈ properClades (P i) ↔ i ≠ owner color z
  privateSupport : ∀ z a, a ∈ tails g z ∪ J z → supportWeight P a = 1
  joinsBound : ∀ z, (J z).card ≤ width g z
  joinsConflict : ∀ z h a, h ∈ anchors g z → a ∈ J z → ¬ compatible h a
  foreignJoin : ∀ z w h a, z ≠ w → h ∈ anchors g z → a ∈ J w → compatible h a

def normalized {n m k : ℕ} (g : Graph n m)
    (C : Finset (Cluster (Taxon g k))) : Finset (Cluster (Taxon g k)) :=
  (C ∩ cores g) ∪ everyAnchor g

def anchorBase {n m : ℕ} (g : Graph n m) (k : ℕ) : ℕ :=
  (k-1) * ∑ z : Group n k, (width g z + 1)

end BinaryMedian
