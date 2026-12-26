import Mathlib

/-! Literal finite clusters, hierarchy edges and the inflationary closure algorithm.
No theorem or domain-specific axiom occurs in this module. -/

noncomputable section

namespace SoftCluster

-- BEGIN SHARED DEFINITIONS
variable {α : Type*} [DecidableEq α]

/-- Ordinary compatibility of rooted clusters. -/
def Compatible (A B : Finset α) : Prop :=
  A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

def Crosses (A B : Finset α) : Prop := ¬ Compatible A B

/-- The adjoint of the input family: clusters compatible with every input cluster. -/
def Stable (F : Finset (Finset α)) (A : Finset α) : Prop :=
  ∀ C ∈ F, Compatible A C

def Hierarchy (H : Finset (Finset α)) : Prop :=
  ∀ A ∈ H, ∀ B ∈ H, Compatible A B

def FullHierarchy [Fintype α] (H : Finset (Finset α)) : Prop :=
  Hierarchy H ∧ Finset.univ ∈ H ∧ ∀ a : α, {a} ∈ H

/-- An edge of the Hasse diagram of a cluster hierarchy, directed from parent to child. -/
def Child (H : Finset (Finset α)) (P C : Finset α) : Prop :=
  C ∈ H ∧ C ⊂ P ∧ ∀ D ∈ H, C ⊂ D → D ⊂ P → False

/-- An existing node cluster or a union of sibling child subtrees.
The empty union is allowed here; nontrivial questions separately require at least two taxa. -/
def SiblingUnion (H : Finset (Finset α)) (A : Finset α) : Prop :=
  A ∈ H ∨ ∃ P ∈ H, ∃ K : Finset (Finset α),
    (∀ C ∈ K, Child H P C) ∧ A = K.biUnion id

/-- One arbitrary legal inflation. The executable reference implementation fixes the
input order; the theorem proves that all choices have the same completed result. -/
def advance (F : Finset (Finset α)) (A : Finset α) : Finset α := by
  classical
  exact if h : ∃ C, C ∈ F ∧ Crosses A C then A ∪ Classical.choose h else A

def closureFuel (F : Finset (Finset α)) : ℕ → Finset α → Finset α
  | 0, A => A
  | k + 1, A => closureFuel F k (advance F A)

def close [Fintype α] (F : Finset (Finset α)) (A : Finset α) : Finset α :=
  closureFuel F (Fintype.card α) A

def PairCandidate [Fintype α] (F : Finset (Finset α)) (A : Finset α) : Prop :=
  ∃ a b : α, a ≠ b ∧ A = close F {a, b}

def MinimalNontrivial (F : Finset (Finset α)) (A : Finset α) : Prop :=
  Stable F A ∧ 2 ≤ A.card ∧
    ∀ B, Stable F B → 2 ≤ B.card → B ⊆ A → B = A

def MinimumNontrivial (F : Finset (Finset α)) (A : Finset α) : Prop :=
  Stable F A ∧ 2 ≤ A.card ∧
    ∀ B, Stable F B → 2 ≤ B.card → A.card ≤ B.card

/-- A literal productive closure trace, allowing any choice of crossed input cluster. -/
inductive Inflate (F : Finset (Finset α)) : Finset α → Finset α → Prop
  | step (A C : Finset α) (hC : C ∈ F) (hcross : Crosses A C) :
      Inflate F A (A ∪ C)
-- END SHARED DEFINITIONS

end SoftCluster
