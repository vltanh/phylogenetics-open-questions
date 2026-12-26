module

public import DiscoSmallDuplication.Defs

open scoped Topology

@[expose] public section

open MeasureTheory Filter
open scoped BigOperators

namespace DiscoSmallDuplication

private def insertLabel (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertLabel x ys

private def sortLabels : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertLabel x (sortLabels xs)

private lemma insert_eq (x : ℕ) (l : List ℕ) : List.orderedInsert (· ≤ ·) x l = insertLabel x l := by
  induction l with
  | nil => exact List.orderedInsert_nil _ _
  | cons y ys ih => rw [List.orderedInsert_cons, insertLabel, ih]

private lemma sort_eq (l : List ℕ) :
    l.mergeSort (fun a b => decide (a ≤ b)) = sortLabels l := by
  rw [List.mergeSort_eq_insertionSort (· ≤ ·)]
  induction l with
  | nil => exact List.insertionSort_nil _
  | cons y ys ih => rw [List.insertionSort_cons, sortLabels, ih, insert_eq]

private def splitByInsertion (left : List Nat) : Option Topology :=
  let p := sortLabels (left.map species)
  if p = [0, 1] ∨ p = [2, 3] then some .ab_cd
  else if p = [0, 2] ∨ p = [1, 3] then some .ac_bd
  else if p = [0, 3] ∨ p = [1, 2] then some .ad_bc
  else none

private def resolveByInsertion : GeneTree → Option Topology
  | .tip _ => none
  | .fork left right =>
    splitByInsertion left.leaves <|> splitByInsertion right.leaves <|>
      resolveByInsertion left <|> resolveByInsertion right

private def quartetByInsertion (tree : GeneTree) : Option Topology :=
  if sortLabels (tree.leaves.map species) == [0, 1, 2, 3] then
    resolveByInsertion tree
  else none

private lemma split_eq (l : List ℕ) : splitTopology l = splitByInsertion l := by
  unfold splitTopology splitByInsertion
  rw [sort_eq]
  split <;> simp_all

private lemma resolve_eq (t : GeneTree) : resolveFour t = resolveByInsertion t := by
  induction t with
  | tip _ => rfl
  | fork l r hl hr => simp only [resolveFour, resolveByInsertion, hl, hr, split_eq]

private lemma quartet_eq : quartet = quartetByInsertion := by
  funext t
  unfold quartet quartetByInsertion
  rw [sort_eq, resolve_eq]

/-- Proposition 2, retaining all ranked histories as separate draws. -/
theorem five_copy_counts (leftOnTie : Bool) :
    (rankedForests 4 ([0, 1, 2, 3, 4].map GeneTree.tip)).length = 180 ∧
    ((selectedQuartets leftOnTie).filter (· == .ab_cd)).length = 13 ∧
    ((selectedQuartets leftOnTie).filter (· == .ac_bd)).length = 8 ∧
    ((selectedQuartets leftOnTie).filter (· == .ad_bc)).length = 8 := by
  unfold selectedQuartets
  rw [quartet_eq]
  cases leftOnTie <;> decide +kernel

theorem uniform_mother_counts :
    (motherQuartets.filter (· == .ab_cd)).length = 60 ∧
    (motherQuartets.filter (· == .ac_bd)).length = 60 ∧
    (motherQuartets.filter (· == .ad_bc)).length = 60 := by
  unfold motherQuartets
  rw [quartet_eq]
  decide +kernel

end DiscoSmallDuplication
