import TkfReversal.Defs

noncomputable section
open scoped BigOperators Classical

namespace TkfReversal

theorem reverseGap_involutive (g : List Bool) : reverseGap (reverseGap g) = g := by
  simp [reverseGap, List.map_reverse, List.map_map, Function.comp_def]

theorem gapCount_append (side : Bool) (a b : List Bool) :
    gapCount side (a ++ b) = gapCount side a + gapCount side b := by
  induction a with
  | nil => simp [gapCount]
  | cons x xs ih => simp [gapCount, ih, Nat.add_assoc]

theorem gapCount_reverse (side : Bool) (g : List Bool) :
    gapCount side g.reverse = gapCount side g := by
  induction g with
  | nil => rfl
  | cons x xs ih =>
      simp [List.reverse_cons, gapCount_append, gapCount, ih, Nat.add_comm]

theorem gapCount_map_not (side : Bool) (g : List Bool) :
    gapCount side (g.map Bool.not) = gapCount (!side) g := by
  induction g with
  | nil => rfl
  | cons x xs ih =>
      cases side <;> cases x <;> simp_all [gapCount]

theorem gapCount_reverseGap (side : Bool) (g : List Bool) :
    gapCount side (reverseGap g) = gapCount (!side) g := by
  rw [reverseGap, gapCount_map_not, gapCount_reverse]

theorem reverseProfile_involutive (A : Profile) :
    reverseProfile (reverseProfile A) = A := by
  induction A with
  | final g => simp [reverseProfile, reverseGap_involutive]
  | matched g A ih => simp [reverseProfile, reverseGap_involutive, ih]

theorem rowLength_reverse (side : Bool) (A : Profile) :
    rowLength side (reverseProfile A) = rowLength (!side) A := by
  induction A with
  | final g => exact gapCount_reverseGap side g
  | matched g A ih => simp [reverseProfile, rowLength, gapCount_reverseGap, ih]

theorem homologyFrom_reverse (i j : ℕ) (A : Profile) :
    homologyFrom i j (reverseProfile A) =
      (homologyFrom j i A).map Prod.swap := by
  induction A generalizing i j with
  | final g => rfl
  | matched g A ih =>
      simp [reverseProfile, homologyFrom, gapCount_reverseGap, ih, Prod.swap]

theorem homology_reverse (A : Profile) :
    homology (reverseProfile A) = (homology A).map Prod.swap := by
  exact homologyFrom_reverse 0 0 A

end TkfReversal
