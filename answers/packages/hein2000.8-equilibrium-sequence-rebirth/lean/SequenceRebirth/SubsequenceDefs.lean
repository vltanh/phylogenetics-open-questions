import Mathlib

/-! Concrete finite ordered-word experiments. Repeated letters do not identify
different choices of ancestral positions: the lists below retain multiplicity. -/

namespace SequenceRebirth

open scoped BigOperators Classical

/-- Sum over every word of exactly `m` letters. -/
noncomputable def wordSum {β : Type*} [Fintype β]
    (m : ℕ) (f : List β → ℝ) : ℝ :=
  match m with
  | 0 => f []
  | m + 1 => ∑ b : β, wordSum m (fun y => f (b :: y))

/-- Every selection of `m` ordered ancestral positions, retaining multiplicities. -/
def subselections {α : Type*} : List α → ℕ → List (List α)
  | _, 0 => [[]]
  | [], _ + 1 => []
  | a :: x, m + 1 => subselections x (m + 1) ++ (subselections x m).map (List.cons a)

/-- Independent emissions from one specified ordered selection. -/
def alignedEmission {α β : Type*} (P : α → β → ℝ) : List α → List β → ℝ
  | [], [] => 1
  | a :: x, b :: y => P a b * alignedEmission P x y
  | _, _ => 0

/-- The ordinary subsequence dynamic program; no inferred alignment is supplied. -/
def subseqScore {α β : Type*} (P : α → β → ℝ) : List α → List β → ℝ
  | _, [] => 1
  | [], _ :: _ => 0
  | a :: x, b :: y => subseqScore P x (b :: y) + P a b * subseqScore P x y

/-- Choose a uniform set of `m` surviving ancestral positions, then emit letters. -/
noncomputable def subseqLaw {α β : Type*} (P : α → β → ℝ)
    (x : List α) (m : ℕ) (y : List β) : ℝ :=
  ((x.length.choose m : ℝ)⁻¹) * subseqScore P x y

/-- All single-position deletions, with multiplicity if letters repeat. -/
def singleDeletions {α : Type*} : List α → List (List α)
  | [] => []
  | a :: x => x :: (singleDeletions x).map (List.cons a)

/-- A finite length experiment followed by its concrete conditional word law. -/
noncomputable def killedWordKernel {α β : Type*} (P : α → β → ℝ)
    (R : ℕ → ℝ) (x : List α) (y : List β) : ℝ :=
  R y.length * subseqLaw P x y.length y

/-- Stationary independent letters, including the unique empty word. -/
def iidWordWeight {β : Type*} (π : β → ℝ) : List β → ℝ
  | [] => 1
  | b :: y => π b * iidWordWeight π y

def equilibriumWordMass {β : Type*} (p : ℕ → ℝ) (π : β → ℝ) (y : List β) : ℝ :=
  p y.length * iidWordWeight π y

/-- Inserting a letter in each ancestral gap enumerates the inverse of a tagged
single deletion. Multiplicities distinguish deletion positions in repeated words. -/
def insertionPreimages {β : Type*} (b : β) : List β → List (List β)
  | [] => [[b]]
  | c :: y => (b :: c :: y) :: (insertionPreimages b y).map (List.cons c)

noncomputable def iidDeletionIncoming {β : Type*} [Fintype β]
    (death : ℝ) (p : ℕ → ℝ) (π : β → ℝ) (y : List β) : ℝ :=
  death * p (y.length + 1) *
    ∑ b : β, ((insertionPreimages b y).map (iidWordWeight π)).sum

end SequenceRebirth
