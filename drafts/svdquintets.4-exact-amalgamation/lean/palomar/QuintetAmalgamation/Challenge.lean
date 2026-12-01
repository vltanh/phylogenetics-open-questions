module
public import Mathlib

open scoped NNReal

/-! Standalone submission challenge. Definitions are copied verbatim, in their
original namespaces. No project proof module is imported. Each intentional
admission is one numbered-paper target; see scripts/targets.json. -/

@[expose] public section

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

namespace QuintetAmalgamationChallenge

open QuintetAmalgamation
variable {α ι : Type*} [DecidableEq α] [Fintype ι]

/-- Theorem 1: unrestricted unique-center identity, `thm:center`. -/
theorem quintet_locality (pick : α → Option Five) (t : QuintetAmalgamation.Tree α)
    (hnodup : (t.labels.filterMap pick).Nodup)
    (hfull : selectedLeaves pick t = Finset.univ) :
    selectedCenters pick t = if Displays (Tree.prune pick t) then 1 else 0 := by
  sorry

/-- Theorem 1: weighted identity, `thm:center`. -/
theorem weighted_quintet_locality (pick : ι → α → Option Five) (w : ι → ℝ≥0)
    (t : QuintetAmalgamation.Tree α) (hnodup : ∀ i, (t.labels.filterMap (pick i)).Nodup)
    (hfull : ∀ i, selectedLeaves (pick i) t = Finset.univ) :
    t.score (quintetWeight pick w) = displayScore pick w t := by
  sorry

/-- Theorem 1: anchored identity under valid input, `thm:center`. -/
theorem anchored_score_of_valid (pick : ι → α → Option Five) (w : ι → ℝ≥0)
    (anchor : α) (A : Finset α) (t : QuintetAmalgamation.Tree α)
    (ht : t.Good) (hn : t ≠ Tree.empty) (hA : t.leaves = A) (ha : anchor ∉ A)
    (hinj : ∀ i, SelectorInjective (pick i))
    (hfull : ∀ i, selectSet (pick i) ({anchor} ∪ A) = Finset.univ) :
    t.score (quintetWeight pick w) = displayScore pick w (Tree.fork (.leaf anchor) t) := by
  sorry

/-- Theorem 2: exact feasibility, `thm:dp`. -/
theorem dp_feasible_iff (C : Finset (Finset α)) (W : Finset α → Finset α → ℝ≥0)
    (fuel : ℕ) (A : Finset α) (hsize : A.card ≤ fuel) :
    dp C W fuel A ≠ ⊥ ↔ ∃ t : QuintetAmalgamation.Tree α, Allowed C t ∧ t.leaves = A := by
  sorry

/-- Theorem 2: attained constrained optimum, `thm:dp`. -/
theorem dp_optimal (C : Finset (Finset α)) (W : Finset α → Finset α → ℝ≥0)
    (fuel : ℕ) (A : Finset α) (hsize : A.card ≤ fuel) (h : dp C W fuel A ≠ ⊥) :
    ∃ t : QuintetAmalgamation.Tree α, Allowed C t ∧ t.leaves = A ∧
      (t.score W : WithBot ℝ≥0) = dp C W fuel A ∧
      ∀ u : QuintetAmalgamation.Tree α, Allowed C u → u.leaves = A → u.score W ≤ t.score W := by
  sorry

/-- Theorem 2: intact-quintet optimizer with anchor, `thm:dp`. -/
theorem anchored_dp_optimal [Fintype ι]
    (C : Finset (Finset α)) (pick : ι → α → Option Five) (w : ι → ℝ≥0)
    (anchor : α) (A : Finset α) (fuel : ℕ)
    (ha : anchor ∉ A) (hinj : ∀ i, SelectorInjective (pick i))
    (hfull : ∀ i, selectSet (pick i) ({anchor} ∪ A) = Finset.univ)
    (hsize : A.card ≤ fuel) (h : dp C (quintetWeight pick w) fuel A ≠ ⊥) :
    ∃ t : QuintetAmalgamation.Tree α, Allowed C t ∧ t.leaves = A ∧
      (t.score (quintetWeight pick w) : WithBot ℝ≥0) =
        dp C (quintetWeight pick w) fuel A ∧
      ∀ u : QuintetAmalgamation.Tree α, Allowed C u → u.leaves = A →
        displayScore pick w (Tree.fork (.leaf anchor) u) ≤
          displayScore pick w (Tree.fork (.leaf anchor) t) := by
  sorry

open QuintetAmalgamation.QuartetReduction

/-- Theorem 3: incidence semantics, `thm:representation`. -/
theorem incidence_semantics (i j : Fin 15) :
    incidence i j = if restrictQuartet i (center j) = quartet j then 1 else 0 := by
  sorry

/-- Theorem 3: exact representability criterion, `thm:representation`. -/
theorem representable_iff_balanced (w : Scores) :
    (∃ a : Scores, transfer a = w) ↔ Balanced w := by
  sorry

/-- Theorem 3: constructive inverse, `thm:representation`. -/
theorem transfer_inverse (w : Scores) (h : Balanced w) :
    transfer (inverse w) = w := by
  sorry

/-- Theorem 3: rank eleven, `thm:representation`. -/
theorem incidence_rank : incidence.rank = 11 := by
  sorry

/-- Theorem 3: group shifts preserve rankings, `thm:representation`. -/
theorem transfer_blockShift (a : Scores) (d : Fin 5 → ℝ) (i : Fin 15) :
    transfer (blockShift a d) i = transfer a i + ∑ c, d c := by
  sorry

/-- Theorem 3: nonnegative shifted weights exist, `thm:representation`. -/
theorem exists_nonnegative_shift (a : Scores) :
    ∃ d : Fin 5 → ℝ,
      (∀ j, 0 ≤ blockShift a d j) ∧
      ∀ i, transfer (blockShift a d) i = transfer a i + ∑ c, d c := by
  sorry

/-- Theorem 4: nonnegative input, `thm:failure`. -/
theorem counterexample_nonnegative (i : Fin 15) : 0 ≤ counterexample i := by
  sorry

/-- Theorem 4: intact optimum equals one, `thm:failure`. -/
theorem counterexample_direct_optimum :
    (∀ i, counterexample i ≤ 1) ∧ counterexample 3 = 1 := by
  sorry

/-- Theorem 4: complete expanded score vector, `thm:failure`. -/
theorem counterexample_expanded_values :
    expandedScores counterexample =
      ![12, 4, 4, 10, 5, 5, 10, 5, 5, 5, 5, 10, 5, 5, 10] := by
  sorry

/-- Theorem 4: unique expanded maximizer, `thm:failure`. -/
theorem counterexample_expanded_unique (i : Fin 15) (h : i ≠ 0) :
    expandedScores counterexample i < expandedScores counterexample 0 := by
  sorry

/-- Theorem 4: no positive multiplicative guarantee, `thm:failure`. -/
theorem counterexample_no_positive_approximation (ratio : ℝ) (hr : 0 < ratio)
    (chosen : Fin 15)
    (hmax : ∀ i, expandedScores counterexample i ≤ expandedScores counterexample chosen) :
    counterexample chosen < ratio * counterexample 3 := by
  sorry

end QuintetAmalgamationChallenge
