module

public import Mathlib

@[expose] public section

open scoped NNReal

/-! Shared definitions used by the submission targets. No main theorem or proof
certificate is imported into the standalone Challenge. Pure proof auxiliaries
(Tree.size, allTrees, centers and the kernel equivalence) remain in proof modules. -/

-- BEGIN SHARED DEFINITIONS
namespace QuintetAmalgamation

inductive Tree (α : Type*) where
  | empty
  | leaf (a : α)
  | fork (left right : Tree α)
  deriving DecidableEq

variable {α β ι : Type*}

namespace Tree

def labels : Tree α → List α
  | empty => []
  | leaf a => [a]
  | fork l r => labels l ++ labels r

def Reduced : Tree α → Prop
  | empty => True
  | leaf _ => True
  | fork l r => Reduced l ∧ Reduced r ∧ l ≠ empty ∧ r ≠ empty

def Good (t : Tree α) : Prop := t.Reduced ∧ t.labels.Nodup

def join : Tree α → Tree α → Tree α
  | empty, r => r
  | l, empty => l
  | l, r => fork l r

def prune (pick : α → Option β) : Tree α → Tree β
  | empty => empty
  | leaf a => match pick a with | none => empty | some b => leaf b
  | fork l r => join (prune pick l) (prune pick r)

variable [DecidableEq α]

def leaves : Tree α → Finset α
  | empty => ∅
  | leaf a => {a}
  | fork l r => leaves l ∪ leaves r

def score (W : Finset α → Finset α → ℝ≥0) : Tree α → ℝ≥0
  | empty => 0
  | leaf _ => 0
  | fork l r => score W l + score W r + W l.leaves r.leaves

end Tree

variable [DecidableEq α]

def splits (A : Finset α) : Finset (Finset α) :=
  A.powerset.filter (fun B => B.Nonempty ∧ B ≠ A)

abbrev Five := Fin 5

def leftPair : Finset Five := {0, 1}
def middle : Finset Five := {2}
def rightPair : Finset Five := {3, 4}

def centerPattern (B C D : Finset Five) : Prop :=
  (B = leftPair ∧ C = middle ∧ D = rightPair) ∨
  (B = leftPair ∧ C = rightPair ∧ D = middle) ∨
  (B = middle ∧ C = leftPair ∧ D = rightPair) ∨
  (B = middle ∧ C = rightPair ∧ D = leftPair) ∨
  (B = rightPair ∧ C = leftPair ∧ D = middle) ∨
  (B = rightPair ∧ C = middle ∧ D = leftPair)

instance (B C D : Finset Five) : Decidable (centerPattern B C D) := by
  unfold centerPattern
  infer_instance

def centerHit (B C D : Finset Five) : ℕ := if centerPattern B C D then 1 else 0

def clades : Tree Five → Finset (Finset Five)
  | .empty => ∅
  | .leaf a => {{a}}
  | .fork l r => insert (l.leaves ∪ r.leaves) (clades l ∪ clades r)

def HasSplit (t : Tree Five) (S : Finset Five) : Prop :=
  S ∈ clades t ∨ Finset.univ \ S ∈ clades t

instance (t : Tree Five) (S : Finset Five) : Decidable (HasSplit t S) := by
  unfold HasSplit
  infer_instance

def Displays (t : Tree Five) : Prop := HasSplit t leftPair ∧ HasSplit t rightPair

instance (t : Tree Five) : Decidable (Displays t) := by
  unfold Displays
  infer_instance

def selectedLeaves (pick : α → Option Five) (t : Tree α) : Finset Five :=
  (t.labels.filterMap pick).toFinset

def selectedCenters (pick : α → Option Five) : Tree α → ℕ
  | .empty => 0
  | .leaf _ => 0
  | .fork l r => selectedCenters pick l + selectedCenters pick r +
      centerHit (selectedLeaves pick l) (selectedLeaves pick r)
        (Finset.univ \ (selectedLeaves pick l ∪ selectedLeaves pick r))

def selectSet (pick : α → Option Five) (A : Finset α) : Finset Five :=
  A.biUnion fun a => match pick a with | none => ∅ | some b => {b}

variable [Fintype ι]

def quintetWeight (pick : ι → α → Option Five) (w : ι → ℝ≥0)
    (B C : Finset α) : ℝ≥0 :=
  ∑ i, w i * (centerHit (selectSet (pick i) B) (selectSet (pick i) C)
    (Finset.univ \ (selectSet (pick i) B ∪ selectSet (pick i) C)) : ℝ≥0)

def displayScore (pick : ι → α → Option Five) (w : ι → ℝ≥0) (t : Tree α) : ℝ≥0 :=
  ∑ i, w i * (if Displays (Tree.prune (pick i) t) then 1 else 0)

def SelectorInjective (pick : α → Option Five) : Prop :=
  ∀ a a' b, pick a = some b → pick a' = some b → a = a'

def Allowed (C : Finset (Finset α)) : Tree α → Prop
  | .empty => False
  | .leaf a => {a} ∈ C
  | .fork l r => Allowed C l ∧ Allowed C r ∧
      Disjoint l.leaves r.leaves ∧ (l.leaves ∪ r.leaves) ∈ C

noncomputable def dp (C : Finset (Finset α)) (W : Finset α → Finset α → ℝ≥0) :
    ℕ → Finset α → WithBot ℝ≥0
  | 0, _ => ⊥
  | fuel + 1, A =>
      if A ∈ C then
        if A.card = 1 then (0 : ℝ≥0)
        else (splits A).sup fun B =>
          dp C W fuel B + dp C W fuel (A \ B) + (W B (A \ B) : WithBot ℝ≥0)
      else ⊥

end QuintetAmalgamation
-- END SHARED DEFINITIONS

-- BEGIN SHARED QUARTET DEFINITIONS
namespace QuintetAmalgamation.QuartetReduction

noncomputable section
open scoped BigOperators

abbrev Scores := Fin 15 → ℝ

def word : Fin 15 → Fin 5 → Fin 5 :=
  ![![1, 2, 0, 3, 4], ![1, 3, 0, 2, 4], ![1, 4, 0, 2, 3],
    ![0, 2, 1, 3, 4], ![0, 3, 1, 2, 4], ![0, 4, 1, 2, 3],
    ![0, 1, 2, 3, 4], ![0, 3, 2, 1, 4], ![0, 4, 2, 1, 3],
    ![0, 1, 3, 2, 4], ![0, 2, 3, 1, 4], ![0, 4, 3, 1, 2],
    ![0, 1, 4, 2, 3], ![0, 2, 4, 1, 3], ![0, 3, 4, 1, 2]]

def center (i : Fin 15) : Fin 5 := word i 2

def leftCherry (i : Fin 15) : Finset (Fin 5) := {word i 0, word i 1}

def rightCherry (i : Fin 15) : Finset (Fin 5) := {word i 3, word i 4}

def restrictQuartet (i : Fin 15) (missing : Fin 5) : Finset (Finset (Fin 5)) :=
  if missing = center i then {leftCherry i, rightCherry i}
  else if missing ∈ leftCherry i then
    {(leftCherry i).erase missing ∪ {center i}, rightCherry i}
  else {leftCherry i, (rightCherry i).erase missing ∪ {center i}}

def quartet (j : Fin 15) : Finset (Finset (Fin 5)) :=
  {leftCherry j, rightCherry j}

def neighbors : Fin 15 → Fin 5 → Fin 15 :=
  ![![0, 3, 6, 11, 14], ![1, 4, 8, 9, 13], ![2, 5, 7, 10, 12],
    ![0, 3, 6, 10, 13], ![1, 4, 7, 9, 14], ![2, 5, 8, 11, 12],
    ![0, 3, 6, 9, 12], ![2, 4, 7, 10, 14], ![1, 5, 8, 11, 13],
    ![1, 4, 6, 9, 12], ![2, 3, 7, 10, 13], ![0, 5, 8, 11, 14],
    ![2, 5, 6, 9, 12], ![1, 3, 8, 10, 13], ![0, 4, 7, 11, 14]]

def incidence : Matrix (Fin 15) (Fin 15) ℝ := fun i j =>
  if j = neighbors i 0 ∨ j = neighbors i 1 ∨ j = neighbors i 2 ∨
     j = neighbors i 3 ∨ j = neighbors i 4 then 1 else 0

def transfer (a : Scores) (i : Fin 15) : ℝ :=
  a (neighbors i 0) + a (neighbors i 1) + a (neighbors i 2) +
    a (neighbors i 3) + a (neighbors i 4)

def blockSum (w : Scores) : Fin 5 → ℝ :=
  ![w 0 + w 1 + w 2, w 3 + w 4 + w 5, w 6 + w 7 + w 8,
    w 9 + w 10 + w 11, w 12 + w 13 + w 14]

def Balanced (w : Scores) : Prop := ∀ c, blockSum w c = blockSum w 0

def inverse (w : Scores) (i : Fin 15) : ℝ :=
  (transfer w i - 2 * w i) / 3 - 4 * blockSum w 0 / 15

def expandedScores (w : Scores) : Scores :=
  incidence.mulVec (incidence.transpose.mulVec w)

def counterexample : Scores := ![0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1]

def blockShift (a : Scores) (d : Fin 5 → ℝ) : Scores :=
  fun j => a j + d (center j)

end
end QuintetAmalgamation.QuartetReduction
-- END SHARED QUARTET DEFINITIONS
