module

public import TripletMin.Main

@[expose] public section
namespace TripletMin
noncomputable section
attribute [local instance] Classical.propDecidable
open Finset PartitionIE

abbrev Profile (α : Type*) := Finset (Finset α × α)

variable {α : Type*} [DecidableEq α]

def IsTriple (S : Finset α) (t : Finset α × α) : Prop :=
  t.1 ⊆ S ∧ t.1.card = 2 ∧ t.2 ∈ S ∧ t.2 ∉ t.1

def onSet (R : Profile α) (S : Finset α) : Profile α :=
  R.filter (IsTriple S)

def Split (S : Finset α) (K : Finset (Finset α)) : Prop :=
  (∀ A ∈ K, A.Nonempty ∧ A ⊂ S) ∧
    (K : Set (Finset α)).PairwiseDisjoint id ∧ K.biUnion id = S

def branch (S A : Finset α) (T : Profile α) : Profile α :=
  T ∪ (A.powersetCard 2 ×ˢ (S \ A))

def display (S : Finset α) (K : Finset (Finset α))
    (children : Finset α → Profile α) : Profile α :=
  K.biUnion fun A => branch S A (children A)

/-- A derivation describes a rooted tree and its complete displayed triplet set.
A split partitions the leaf set into proper nonempty child sets. -/
inductive Tree : Finset α → Profile α → Prop
  | leaf (x : α) : Tree {x} ∅
  | root {S : Finset α} {K : Finset (Finset α)} {children : Finset α → Profile α}
      (hs : 2 ≤ S.card) (split : Split S K) (sub : ∀ A ∈ K, Tree A (children A)) :
      Tree S (display S K children)

def Unsplittable (R : Profile α) (S A : Finset α) : Prop :=
  ∀ t ∈ onSet R S, ∀ x ∈ t.1, ∀ y ∈ t.1, x ∈ A ↔ y ∈ A

def cell (R : Profile α) (S : Finset α) (x : α) : Finset α :=
  S.filter fun y => ∀ A, Unsplittable R S A → (x ∈ A ↔ y ∈ A)

def Components (R : Profile α) (S : Finset α) {c : ℕ} (C : Fin c → Finset α) : Prop :=
  ComponentPartition S C ∧ (∀ x ∈ S, ∃ i, C i = cell R S x)

def cells (R : Profile α) (S : Finset α) := S.image (cell R S)
def enumCells (R : Profile α) (S : Finset α) (i : Fin (cells R S).card) : Finset α :=
  ((cells R S).equivFin.symm i).val

def fee (S : Finset α) (opt : Finset α → ℕ) (A : Finset α) :=
  opt A + A.card.choose 2 * (S.card - A.card)

def decision (R : Profile α) (S : Finset α) (q : ℕ) : Prop :=
  ∃ T, Tree S T ∧ onSet R S ⊆ T ∧ T.card ≤ q

def entry (R : Profile α) (cap : ℕ) (S : Finset α) (opt : Finset α → ℕ) : ℕ :=
  let answers := PartitionIE.algebraicCosts cap
    (localFamilies (r := (cells R S).card) S (enumCells R S))
    (localWeights S (enumCells R S) opt)
  (insert (cap + 1) answers).min' (Finset.insert_nonempty _ _)

def table (R : Profile α) (cap : ℕ) : ℕ → Finset α → ℕ
  | 0, _ => 0
  | k + 1, S => if S.card ≤ 1 then 0 else entry R cap S (table R cap k)

end
end TripletMin
