import Mathlib

/-! Literal UPGMA on finite blocks of labelled leaves.  No theorem is assumed
about a clustering implementation: cluster distances are original-data means. -/
namespace GuideTies

open scoped BigOperators

abbrev Block := Finset ℕ
abbrev Partition := Finset Block
abbrev Event := Block × Block

structure Matrix where
  entry : ℕ → ℕ → ℚ
  symmetric : ∀ i j, entry i j = entry j i

/-- A finite family of nonempty, pairwise-disjoint clusters. -/
def WellFormed (P : Partition) : Prop :=
  (∀ A ∈ P, A.Nonempty) ∧
  (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)

/-- The arithmetic mean over original cross-cluster distances. -/
def average (d : Matrix) (A B : Block) : ℚ :=
  (∑ i ∈ A, ∑ j ∈ B, d.entry i j) / ((A.card : ℚ) * (B.card : ℚ))

def join (P : Partition) (A B : Block) : Partition :=
  insert (A ∪ B) ((P.erase A).erase B)

/-- The exact global-minimum rule, with all equal-distance choices allowed. -/
def Minimum (d : Matrix) (P : Partition) (A B : Block) : Prop :=
  A ∈ P ∧ B ∈ P ∧ A ≠ B ∧
    ∀ C ∈ P, ∀ D ∈ P, C ≠ D → average d A B ≤ average d C D

/-- Only incident ties matter to this particular proposed merge. -/
def Isolated (d : Matrix) (P : Partition) (A B : Block) : Prop :=
  ∀ C ∈ P, C ≠ A → C ≠ B →
    average d A B < average d A C ∧ average d A B < average d B C

def StrictMinimum (d : Matrix) (P : Partition) (A B : Block) : Prop :=
  Minimum d P A B ∧ Isolated d P A B

/-- An actual complete sequence of global-minimum pair merges. -/
inductive Run (d : Matrix) : Partition → List Event → Prop
  | done {P} (small : P.card ≤ 1) : Run d P []
  | cons {P A B tail} (first : Minimum d P A B)
      (rest : Run d (join P A B) tail) : Run d P ((A, B) :: tail)

/-- The same run, with the two incident distance rows audited at every step. -/
inductive StrictRun (d : Matrix) : Partition → List Event → Prop
  | done {P} (small : P.card ≤ 1) : StrictRun d P []
  | cons {P A B tail} (first : StrictMinimum d P A B)
      (rest : StrictRun d (join P A B) tail) : StrictRun d P ((A, B) :: tail)

/-- Newly created clades; initial blocks may be added to every output equally. -/
def clades : List Event → Finset Block
  | [] => ∅
  | (A, B) :: tail => insert (A ∪ B) (clades tail)

/-- Unranked binary guide-hierarchy uniqueness, not equality of merge times. -/
def UniqueOutput (d : Matrix) (P : Partition) (H : Finset Block) : Prop :=
  ∀ trace, Run d P trace → clades trace = H

end GuideTies
