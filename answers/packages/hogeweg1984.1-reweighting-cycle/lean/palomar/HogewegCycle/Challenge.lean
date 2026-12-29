module

public import Mathlib

@[expose] public section

namespace HogewegCycleChallenge

abbrev Matching (L : ℕ) := List (Fin L × Fin L)

def Ordered {L : ℕ} (m : Matching L) : Prop :=
  m.Pairwise (fun a b => a.1 < b.1 ∧ a.2 < b.2)

def diagonal (L : ℕ) : Matching L :=
  (List.finRange L).map (fun i => (i, i))

/-- Variable slots are the complement of the common separator positions. -/
def GuardedScore {L : ℕ} (v : ℕ) (variableSlots : Finset (Fin L))
    (score : Fin L → Fin L → ℚ) : Prop :=
  variableSlots.card ≤ v ∧
  (∀ i ∈ variableSlots, ∀ j ∈ variableSlots, i < j → i.val + v < j.val) ∧
  (∀ i j, 0 ≤ score i j ∧ score i j ≤ 1) ∧
  (∀ i, i ∉ variableSlots → score i i = 1) ∧
  (∀ i j, ((i ∈ variableSlots ∧ j ∉ variableSlots) ∨
    (i ∉ variableSlots ∧ j ∈ variableSlots)) → score i j = 0)

def alignmentScore {L : ℕ} (score : Fin L → Fin L → ℚ)
    (gapCost : Matching L → ℚ) (m : Matching L) : ℚ :=
  (m.map fun p => score p.1 p.2).sum - gapCost m

abbrev Taxon := Fin 8
abbrev Column := Taxon → ℕ
abbrev Distance := Taxon → Taxon → ℚ

inductive Tree where
  | leaf (i : Taxon)
  | join (left right : Tree)

def Tree.leaves : Tree → List Taxon
  | .leaf i => [i]
  | .join a b => a.leaves ++ b.leaves

def Tree.clades : Tree → List (Finset Taxon)
  | .leaf i => [{i}]
  | .join a b => (a.leaves ++ b.leaves).toFinset :: (a.clades ++ b.clades)

def Valid (t : Tree) : Prop :=
  t.leaves.Perm (List.finRange 8)

def SameRooted (a b : Tree) : Prop :=
  ∀ s, s ∈ a.clades ↔ s ∈ b.clades

def DisplaysSplit (t : Tree) (s : Finset Taxon) : Prop :=
  2 ≤ s.card ∧ s.card ≤ 6 ∧ (s ∈ t.clades ∨ (Finset.univ \ s) ∈ t.clades)

def SameUnrooted (a b : Tree) : Prop :=
  ∀ s, DisplaysSplit a s ↔ DisplaysSplit b s

def fitch (x : Column) : Tree → Finset ℕ × ℕ
  | .leaf i => ({x i}, 0)
  | .join a b =>
    let (s, c) := fitch x a
    let (t, d) := fitch x b
    let common := s ∩ t
    if common = ∅ then (s ∪ t, c + d + 1) else (common, c + d)

def siteWeight (t : Tree) (x : Column) : ℚ :=
  ((Finset.univ.image x).card : ℚ) / ((fitch x t).2 + 1 : ℕ)

def mismatchDistance (xs : List Column) (w : Column → ℚ) (i j : Taxon) : ℚ :=
  (xs.map fun x => if x i = x j then 0 else w x).sum

def meanDistance (d : Distance) (a b : Tree) : ℚ :=
  ((a.leaves.map fun i => (b.leaves.map fun j => d i j).sum).sum) /
    ((a.leaves.length * b.leaves.length : ℕ) : ℚ)

def SamePair (a b c e : Tree) : Prop :=
  (a = c ∧ b = e) ∨ (a = e ∧ b = c)

def Merge (d : Distance) (strict : Bool) (before after : List Tree) : Prop :=
  ∃ (a b : Tree) (rest : List Tree),
    before.Perm (a :: b :: rest) ∧ after.Perm (Tree.join a b :: rest) ∧
    ∀ c ∈ before, ∀ e ∈ before, c ≠ e → ¬ SamePair a b c e →
      if strict then meanDistance d a b < meanDistance d c e
      else meanDistance d a b ≤ meanDistance d c e

def RunsTo (d : Distance) (strict : Bool) (t : Tree) : Prop :=
  Relation.ReflTransGen (Merge d strict) ((List.finRange 8).map Tree.leaf) [t]

def rawColumns : List (List ℕ) :=
  [[3,3,3,3,1,0,2,3], [2,2,3,3,1,3,1,1], [3,1,0,3,2,2,1,0],
   [2,2,0,3,2,3,1,3], [2,3,0,3,3,0,1,3], [1,3,2,0,0,1,1,3],
   [0,2,2,3,1,1,0,2], [2,0,3,2,3,3,0,3], [3,1,2,1,2,1,1,1],
   [3,3,3,2,3,0,2,1], [1,3,3,3,0,2,3,3], [3,1,0,1,3,0,2,1],
   [1,1,0,3,1,2,0,3], [1,2,2,0,1,3,0,1], [0,0,3,0,2,1,3,1],
   [3,0,3,3,3,3,1,3], [0,3,3,1,3,1,1,1], [1,0,2,3,0,3,2,3],
   [3,0,1,0,3,2,3,0]]

def «example» : List Column :=
  rawColumns.map (fun col i => col.getD i.val 0)

def guardedRow (i : Taxon) : List ℕ :=
  (((«example».map fun x => [x i]).intersperse (List.replicate 20 4))).flatten

def initialDistance : Distance := mismatchDistance «example» (fun _ => 1)

def updateDistance (t : Tree) : Distance := mismatchDistance «example» (siteWeight t)

def quartetCluster : Tree :=
  .join (.leaf 2) (.join (.leaf 1) (.join (.leaf 3) (.leaf 7)))

def aeCluster : Tree := .join (.leaf 0) (.leaf 4)

def firstGuide : Tree :=
  .join (.leaf 6) (.join aeCluster (.join (.leaf 5) quartetCluster))

def secondGuide : Tree :=
  .join (.leaf 6) (.join (.leaf 5) (.join aeCluster quartetCluster))


/-- Lemma 1. On each guarded pair or ancestral comparison the diagonal uniquely maximizes score. -/
theorem guard_forces_alignment {L : ℕ} (v : ℕ) (variableSlots : Finset (Fin L))
    (score : Fin L → Fin L → ℚ) (gapCost : Matching L → ℚ)
    (guarded : GuardedScore v variableSlots score)
    (zero : gapCost (diagonal L) = 0)
    (positive : ∀ m, Ordered m → m ≠ diagonal L → 0 < gapCost m)
    {m : Matching L} (ordered : Ordered m) (different : m ≠ diagonal L) :
    alignmentScore score gapCost m < alignmentScore score gapCost (diagonal L) := by
  sorry

/-- Theorem 2, first conclusion. Strict runs alternate between distinct unrooted topologies. -/
theorem strict_two_cycle :
    ¬ SameUnrooted firstGuide secondGuide ∧
    (∃ t, RunsTo initialDistance true t) ∧
    (∃ t, RunsTo (updateDistance firstGuide) true t) ∧
    (∃ t, RunsTo (updateDistance secondGuide) true t) ∧
    (∀ t, RunsTo initialDistance true t → SameRooted t firstGuide) ∧
    (∀ t, RunsTo (updateDistance firstGuide) true t → SameRooted t secondGuide) ∧
    (∀ t, RunsTo (updateDistance secondGuide) true t → SameRooted t firstGuide) := by
  sorry

/-- Theorem 2, second conclusion. No valid input guide matches an output even up to unrooting. -/
theorem no_unrooted_fixed_point (before after : Tree) (valid : Valid before)
    (run : RunsTo (updateDistance before) false after) :
    ¬ SameUnrooted before after := by
  sorry

end HogewegCycleChallenge
