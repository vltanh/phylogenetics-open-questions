import Mathlib

namespace GapBatches
open scoped BigOperators

abbrev GapBatches.Matrix (R C X : Type) := R → C → X
abbrev Patch (R C X : Type) := R → C → Option X

variable {R C X : Type}

def applyPatch (old : GapBatches.Matrix R C X) (p : Patch R C X) : GapBatches.Matrix R C X :=
  fun r c => (p r c).getD (old r c)

def merge (p q : Patch R C X) : Patch R C X :=
  fun r c => match p r c with
    | some value => some value
    | none => q r c

def merged (ps : List (Patch R C X)) : Patch R C X :=
  ps.foldr merge (fun _ _ => none)

def DisjointWrites (p q : Patch R C X) : Prop :=
  ∀ r c, ¬ ((p r c).isSome ∧ (q r c).isSome)

def DisjointColumns (p q : Patch R C X) : Prop :=
  ∀ r s c, ¬ ((p r c).isSome ∧ (q s c).isSome)

def ReadsOnly (spec : GapBatches.Matrix R C X → Option (Patch R C X)) (reads : Set (R × C)) : Prop :=
  ∀ a b, (∀ r c, (r,c) ∈ reads → a r c = b r c) → spec a = spec b

abbrev PairScore (R X : Type) := R → R → X → X → ℚ

variable [Fintype R] [Fintype C] [LinearOrder R]

def numerator (f : PairScore R X) (a : GapBatches.Matrix R C X) : ℚ :=
  ∑ c : C, ∑ i : R, ∑ j : R, if i < j then f i j (a i c) (a j c) else 0

def gain (f : PairScore R X) (a : GapBatches.Matrix R C X) (p : Patch R C X) : ℚ :=
  numerator f (applyPatch a p) - numerator f a

def mixed (f : PairScore R X) (a : GapBatches.Matrix R C X) (p q : Patch R C X) : ℚ :=
  ∑ c : C, ∑ i : R, ∑ j : R,
    if i < j then
      let x := a i c
      let y := a j c
      match p i c, q j c, q i c, p j c with
      | some x', some y', _, _ =>
          f i j x' y' - f i j x' y - f i j x y' + f i j x y
      | _, _, some x', some y' =>
          f i j x' y' - f i j x' y - f i j x y' + f i j x y
      | _, _, _, _ => 0
    else 0

def sumMixed (f : PairScore R X) (a : GapBatches.Matrix R C X) :
    List (Patch R C X) → ℚ
  | [] => 0
  | p :: ps => (ps.map (mixed f a p)).sum + sumMixed f a ps

def gapBlock (d : ℕ) : List (Option X) :=
  List.replicate d none

def toyPosition (moved : Bool) (residue : ℕ) : ℕ :=
  if moved then residue else residue + 1

def pairMatches (support : Finset (ℕ × ℕ)) (movedLeft movedRight : Bool) : ℕ :=
  (support.filter
    (fun pair => toyPosition movedLeft pair.1 = toyPosition movedRight pair.2)).card

def cutLibrary (edge : Bool) : Finset (ℕ × ℕ) :=
  if edge then {(1,0),(3,4)} else {(2,0),(4,2)}

def cutNumerator {n : ℕ} (edge : Fin n → Fin n → Bool) (moved : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n,
    if i < j then pairMatches (cutLibrary (edge i j)) (moved i) (moved j) else 0

def cutSize {n : ℕ} (edge : Fin n → Fin n → Bool) (moved : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n,
    if i < j ∧ edge i j = true ∧ moved i ≠ moved j then 1 else 0

def stationaryLibrary : Finset (ℕ × ℕ) :=
  {(0,0),(3,5)}

def regressionNumerator (movedLeft movedRight : Bool) : ℕ :=
  2 * pairMatches (cutLibrary true) movedLeft movedRight +
    pairMatches stationaryLibrary movedLeft false +
    pairMatches stationaryLibrary movedRight false

end GapBatches
namespace GapBatchesChallenge
open GapBatches

variable {R C X : Type}

theorem relocation_preserves_row_word (d : ℕ) (a b c : List (Option X)) :
    (a ++ gapBlock d ++ b ++ c).filterMap id =
      (a ++ b ++ gapBlock d ++ c).filterMap id := by
  sorry

theorem clean_recipe_stays_valid (a : GapBatches.Matrix R C X) (q : Patch R C X)
    (reads : Set (R × C)) (spec : GapBatches.Matrix R C X → Option (Patch R C X))
    (dependency : ReadsOnly spec reads)
    (clean : ∀ r c, (r,c) ∈ reads → q r c = none) :
    spec (applyPatch a q) = spec a := by
  sorry

variable [Fintype R] [Fintype C] [LinearOrder R]

theorem batch_numerator (f : PairScore R X) (a : GapBatches.Matrix R C X)
    (ps : List (Patch R C X)) (compatible : ps.Pairwise DisjointWrites) :
    gain f a (merged ps) = (ps.map (gain f a)).sum + sumMixed f a ps := by
  sorry

theorem refresh_gain (f : PairScore R X) (a : GapBatches.Matrix R C X)
    (p : Patch R C X) (qs : List (Patch R C X))
    (compatible : qs.Pairwise DisjointWrites)
    (stableWrites : ∀ q ∈ qs, DisjointWrites p q) :
    gain f (applyPatch a (merged qs)) p =
      gain f a p + (qs.map (mixed f a p)).sum := by
  sorry

theorem disjoint_columns_add (f : PairScore R X) (a : GapBatches.Matrix R C X)
    (ps : List (Patch R C X)) (separated : ps.Pairwise DisjointColumns) :
    gain f a (merged ps) = (ps.map (gain f a)).sum := by
  sorry

theorem normalized_improvement (base gainValue oldLength newLength pairWeight : ℚ)
    (oldPositive : 0 < oldLength) (newPositive : 0 < newLength)
    (weightPositive : 0 < pairWeight) :
    base / (pairWeight * oldLength) < (base + gainValue) / (pairWeight * newLength) ↔
      base * (newLength - oldLength) < oldLength * gainValue := by
  sorry

theorem cut_pair_support (edge movedLeft movedRight : Bool) :
    pairMatches (cutLibrary edge) movedLeft movedRight =
      if edge = true ∧ movedLeft ≠ movedRight then 1 else 0 := by
  sorry

theorem cut_batch_score {n : ℕ} (edge : Fin n → Fin n → Bool) (moved : Fin n → Bool) :
    cutNumerator edge moved = cutSize edge moved := by
  sorry

theorem positive_singletons_negative_batch :
    regressionNumerator false false = 2 ∧
    regressionNumerator true false = 3 ∧
    regressionNumerator false true = 3 ∧
    regressionNumerator true true = 0 := by
  sorry

end GapBatchesChallenge
