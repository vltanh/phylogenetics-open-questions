module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace FiveBinaryMedian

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

def pathNode {n m : ℕ} (g : Graph n m) (e : Fin m) (s : Fin 6) : Fin (n + 4*m) :=
  if h : s.val = 0 then
    ⟨(g.endpoints e).1.val, by have := (g.endpoints e).1.isLt; omega⟩
  else if h' : s.val = 5 then
    ⟨(g.endpoints e).2.val, by have := (g.endpoints e).2.isLt; omega⟩
  else
    ⟨n + 4 * e.val + (s.val - 1), by have := e.isLt; have := s.isLt; omega⟩

def replacedEdge {n m : ℕ} (g : Graph n m) (e : Fin m) (j : Fin 5) :
    Fin (n + 4*m) × Fin (n + 4*m) :=
  (pathNode g e ⟨j.val, by have := j.isLt; omega⟩,
    pathNode g e ⟨j.val + 1, by have := j.isLt; omega⟩)

def cyclePositions (s : Fin 5) : Finset (Fin 5) :=
  ![{0,1}, {2,3}, {0,4}, {1,2}, {3,4}] s

def vertexPositions {n m : ℕ} (v : Fin (n+4*m)) : Finset (Fin 5) :=
  if v.val < n then cyclePositions 0 else
    cyclePositions ⟨((v.val-n) % 4) + 1, by omega⟩

inductive Taxon (n m L : ℕ)
  | marker : Fin n → Taxon n m L
  | witness : Fin m → Taxon n m L
  | privateTaxon : Fin n → Fin L → Taxon n m L
  deriving DecidableEq, Fintype

def core {n m L : ℕ} (g : Graph n m) (v : Fin n) : Cluster (Taxon n m L) :=
  insert (.marker v) (((Finset.univ : Finset (Fin m)).filter
    (fun e => v = (g.endpoints e).1 ∨ v = (g.endpoints e).2)).image Taxon.witness)

def block {n m L : ℕ} (v : Fin n) : Cluster (Taxon n m L) :=
  Finset.univ.image (Taxon.privateTaxon v)

def prefix {n m L : ℕ} (v : Fin n) (j offset : ℕ) : Cluster (Taxon n m L) :=
  ((Finset.univ : Finset (Fin L)).filter (fun i => (i.val + L - offset % L) % L < j)).image
    (Taxon.privateTaxon v)

def active {n m L : ℕ} (g : Graph n m) (v : Fin n) (j : ℕ) : Cluster (Taxon n m L) :=
  core g v ∪ prefix v j 0

def activeBank {n m L : ℕ} (g : Graph n m) (v : Fin n) : Finset (Cluster (Taxon n m L)) :=
  (Finset.Icc 1 (L-1)).image (active g v)

def privateBank {n m L : ℕ} (v : Fin n) (start : ℕ) : Finset (Cluster (Taxon n m L)) :=
  (Finset.Icc 2 (L-1)).image (fun j => prefix v j start)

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

def allDesignated {n m L k : ℕ} (g : Graph n m) (slots : Fin n → Finset (Fin k)) :
    Finset (Cluster (Taxon n m L)) :=
  (Finset.univ : Finset (Fin n)).biUnion fun v => activeBank g v ∪
    ((Finset.univ \ slots v).biUnion fun i => privateBank v i.val)

def residualCount {n m L k : ℕ} (g : Graph n m) (slots : Fin n → Finset (Fin k))
    (P : Profile (Taxon n m L) k) : ℕ :=
  ∑ i : Fin k, (properClades (P i) \ allDesignated g slots).card

def realizes {n m L k : ℕ} (g : Graph n m) (slots : Fin n → Finset (Fin k))
    (P : Profile (Taxon n m L) k) : Prop :=
  (∀ i, isFull (P i)) ∧
  (∀ v A, A ∈ activeBank g v → supportWeight P A = 2) ∧
  (∀ v i, i ∉ slots v → ∀ A ∈ privateBank v i.val, supportWeight P A = 1) ∧
  residualCount g slots P ≤ k*(3*n+m)

end FiveBinaryMedian
