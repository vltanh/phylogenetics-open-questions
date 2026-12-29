module

public import LoanCriteria.GridDefs

@[expose] public section

namespace LoanCriteria

noncomputable section

open scoped Classical

/-- Equal undirected edge sets have the same contact cost. -/
abbrev Row (E : Type*) := Finset E × ℕ

def Uses {E : Type*} (a b : Row E) : Prop := a.1 ⊆ b.1 ∧ a.2 ≤ b.2

def fuse {E : Type*} (a b : Row E) : Row E :=
  (a.1 ∪ b.1, a.2 + b.2)

def cross {E : Type*} (A B : Finset (Row E)) : Finset (Row E) :=
  A.biUnion fun x => B.image (fuse x)

def prune {E : Type*} (A : Finset (Row E)) : Finset (Row E) :=
  A.filter fun y => ∀ x ∈ A, Uses x y → x = y

def products {E : Type*} : List (Finset (Row E)) → Finset (Row E)
  | [] => {(∅,0)}
  | A :: r => cross A (products r)

def search {E : Type*} : List (Finset (Row E)) → Finset (Row E)
  | [] => {(∅,0)}
  | A :: r => prune (cross A (search r))

def optionRow {V S : Type*} [Fintype V] (G : Genetic V) (q : V → V) (c : V → S) :
    Row (Sym2 V) :=
  ((transmissions G q c).image (fun x => s(x, q x)), (transmissions G q c).card)

def choices {V S : Type*} [Fintype V] [Fintype S] (G : Genetic V) (h : ℕ)
    (tip : V → S) : Finset (Row (Sym2 V)) :=
  (Finset.univ.filter fun z : (V → V) × (V → S) =>
    Extension G h tip z.2 ∧ ConvexHistory G z.1 z.2 ∧
      ∀ x, z.1 x ≠ G.parent x → z.2 (z.1 x) = z.2 x).image
    fun z => optionRow G z.1 z.2

/-- The first coordinate counts characters lacking a genetic history. -/
def incompatible {E : Type*} : List (Finset (Row E)) → ℕ
  | [] => 0
  | A :: r => (if (∅,0) ∈ A then 0 else 1) + incompatible r

abbrev Score := ℕ × ℕ × ℕ

def price {E : Type*} (i : ℕ) (y : Row E) : Score := (i, y.1.card, y.2)

def Fits {E : Type*} (K : Finset (List (Finset (Row E)))) (b p l : ℕ) : Prop :=
  ∃ T ∈ K, ∃ y ∈ products T, incompatible T ≤ b ∧ y.1.card ≤ p ∧ y.2 ≤ l

def Exact {E : Type*} (K : Finset (List (Finset (Row E)))) (b p l : ℕ) : Prop :=
  Fits K b p l ∧ ∀ i j k, i ≤ b → j ≤ p → k ≤ l → Fits K i j k → (i,j,k) = (b,p,l)

def Boundary (F : ℕ → ℕ → ℕ → Prop) (b p l : ℕ) : Prop :=
  F b p l ∧ (∀ i < b, ¬ F i p l) ∧ (∀ j < p, ¬ F b j l) ∧ (∀ k < l, ¬ F b p k)

def scores {E : Type*} (K : Finset (List (Finset (Row E)))) : Finset Score :=
  K.biUnion fun T => (search T).image (price (incompatible T))

def Within (A : Finset Score) (b p l : ℕ) : Prop :=
  ∃ s ∈ A, s.1 ≤ b ∧ s.2.1 ≤ p ∧ s.2.2 ≤ l

def Fair (A : Finset Score) (b p l : ℕ) : Prop :=
  (b,p,l) ∈ A ∧ ∀ i j k, (i,j,k) ∈ A → i ≤ b → j ≤ p → k ≤ l → (i,j,k) = (b,p,l)

end

end LoanCriteria
