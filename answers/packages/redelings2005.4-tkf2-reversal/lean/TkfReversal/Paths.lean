import TkfReversal.Balance

noncomputable section
open scoped BigOperators Classical

namespace TkfReversal

theorem walk_gap_final (K : Kernel) (b : Bool) (g : List Bool) :
    walkWeight K.step K.finish (gapState b) (g.map gapState) =
      gapTail (fun a c => K.step (gapState a) (gapState c))
        (fun c => K.finish (gapState c)) b g := by
  induction g generalizing b with
  | nil => rfl
  | cons c cs ih => simp [walkWeight, gapTail, ih]

theorem walk_gap_match (K : Kernel) (b : Bool) (g : List Bool) (w : List State) :
    walkWeight K.step K.finish (gapState b) (g.map gapState ++ State.paired :: w) =
      gapTail (fun a c => K.step (gapState a) (gapState c))
        (fun c => K.step (gapState c) .paired) b g *
          walkWeight K.step K.finish .paired w := by
  induction g generalizing b with
  | nil => rfl
  | cons c cs ih => simp [walkWeight, gapTail, ih, mul_assoc]

theorem wordWeightFrom_paired (K : Kernel) (w : List State) :
    wordWeightFrom K true w = walkWeight K.step K.finish .paired w := by
  cases w <;> rfl

theorem wordWeightFrom_final (K : Kernel) (left : Bool) (g : List Bool) :
    wordWeightFrom K left (g.map gapState) = gapWeight K left false g := by
  cases g with
  | nil => rfl
  | cons b bs =>
      simp [wordWeightFrom, gapWeight, scalarGapWeight, rightExit, walk_gap_final]

theorem wordWeightFrom_match (K : Kernel) (left : Bool) (g : List Bool) (w : List State) :
    wordWeightFrom K left (g.map gapState ++ State.paired :: w) =
      gapWeight K left true g * wordWeightFrom K true w := by
  rw [wordWeightFrom_paired]
  cases g with
  | nil => rfl
  | cons b bs =>
      simp [wordWeightFrom, gapWeight, scalarGapWeight, directWeight,
        rightExit, walk_gap_match, mul_assoc]

theorem profile_weight_factorization (K : Kernel) (left : Bool) (A : Profile) :
    wordWeightFrom K left (profileWord A) = blockWeightFrom K left A := by
  induction A generalizing left with
  | final g => exact wordWeightFrom_final K left g
  | matched g A ih =>
      simp only [profileWord, blockWeightFrom, wordWeightFrom_match, ih]

theorem profileWeight_eq_blocks (K : Kernel) (A : Profile) :
    profileWeight K A = blockWeightFrom K false A := by
  have hw : wordWeight K (profileWord A) = wordWeightFrom K false (profileWord A) := by
    cases profileWord A <;> rfl
  rw [profileWeight, hw, profile_weight_factorization]

theorem blockWeight_reversal (K : Kernel) (hK : Balanced K) (left : Bool) (A : Profile) :
    blockWeightFrom K left (reverseProfile A) = blockWeightFrom K left A := by
  induction A generalizing left with
  | final g => exact gapWeight_reversal K hK left false g
  | matched g A ih =>
      simp [reverseProfile, blockWeightFrom, gapWeight_reversal K hK, ih]

theorem profileWeight_reversal (K : Kernel) (hK : Balanced K) (A : Profile) :
    profileWeight K (reverseProfile A) = profileWeight K A := by
  rw [profileWeight_eq_blocks, profileWeight_eq_blocks]
  exact blockWeight_reversal K hK false A

end TkfReversal
