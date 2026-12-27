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

/-- An occupied cell records its row and the index of its residue.
An absent row in a column is a gap. -/
abbrev Column := Finset (ℕ × ℕ)
abbrev Profile := List Column
abbrev Profiles := Block → Profile
abbrev MergeRule := Block → Block → Profile → Profile → Profile → Prop

def keepRows (A : Block) (c : Column) : Column :=
  c.filter fun x => x.1 ∈ A

/-- Restriction discards columns that become empty. -/
def projectRows (A : Block) : Profile → Profile
  | [] => []
  | c :: cs =>
    if keepRows A c = ∅ then projectRows A cs
    else keepRows A c :: projectRows A cs

def Supported (P : Partition) (f : Profiles) : Prop :=
  ∀ C ∈ P, projectRows C (f C) = f C

/-- A rule may admit several outputs. Every merge preserves both child profiles. -/
structure Progressive (M : MergeRule) : Prop where
  total : ∀ A B x y, Disjoint A B → projectRows A x = x → projectRows B y = y →
    ∃ z, M A B x y z
  preserve : ∀ A B x y z, M A B x y z →
    projectRows A z = x ∧ projectRows B z = y ∧ projectRows (A ∪ B) z = z

def storeProfile (f : Profiles) (U : Block) (z : Profile) : Profiles :=
  fun C => if C = U then z else f C

/-- Reachability depends on distances alone. -/
inductive Reach (d : Matrix) : Partition → Partition → Prop
  | refl {P} : Reach d P P
  | step {P Q A B} (hm : Minimum d P A B)
      (rest : Reach d (join P A B) Q) : Reach d P Q

inductive Aligned (d : Matrix) (M : MergeRule) : Partition → Profiles → List Event → Profile → Prop
  | done {A f} : Aligned d M {A} f [] (f A)
  | step {P f A B z y tail} (hm : Minimum d P A B) (hz : M A B (f A) (f B) z)
      (rest : Aligned d M (join P A B) (storeProfile f (A ∪ B) z) tail y) :
      Aligned d M P f ((A,B)::tail) y

def LocalAgreement (d : Matrix) (M : MergeRule) (P : Partition) (y : Profile) : Prop :=
  ∀ Q, Reach d P Q → ∀ A B, Minimum d Q A B →
    ∀ z, M A B (projectRows A y) (projectRows B y) z → z = projectRows (A ∪ B) y

def StableAlignment (d : Matrix) (M : MergeRule) (P : Partition) (f : Profiles)
    (y : Profile) : Prop :=
  ∀ t z, Aligned d M P f t z → z = y

def DifferentGuides (d : Matrix) (M : MergeRule) (P : Partition) (f : Profiles) : Prop :=
  ∃ s t x y, Aligned d M P f s x ∧ Aligned d M P f t y ∧ clades s ≠ clades t ∧ x ≠ y

end GuideTies
