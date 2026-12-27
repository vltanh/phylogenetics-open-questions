import LabeledRF.Main

/- Source-reviewed draft, not compiled. See docs/ALIGNMENT.md. -/
namespace LabeledRFChallenge
open LabeledRF

theorem runs_stutter (color x : Bool) («prefix» suffix : List Bool) :
    runs color («prefix» ++ x :: x :: suffix) =
      runs color («prefix» ++ x :: suffix) := by
  exact LabeledRF.runs_stutter color x «prefix» suffix

theorem runs_change_le (color x y : Bool) («prefix» suffix : List Bool) :
    runs color («prefix» ++ x :: suffix) ≤
      runs color («prefix» ++ y :: suffix) + 1 := by
  exact LabeledRF.runs_change_le color x y «prefix» suffix

theorem word_collapse_exact (word : List Bool) (color : Bool) (hne : word ≠ []) :
    WordTrace word [color] (word.length - 1) (runs (!color) word) := by
  exact LabeledRF.word_collapse_exact word color hne

theorem quartet_flip_lower_bound {a b : Core} {moves : List Move}
    (h : Trace a b moves) (different : a.shape ≠ b.shape) :
    barrierCost a b ≤ tally .flip moves := by
  exact LabeledRF.quartet_flip_lower_bound h different

theorem elrf_certificate {α : Type*} [DecidableEq α]
    {oldSplits newSplits : Finset α} {a b : Core} {moves : List Move}
    (hs : SplitTrace oldSplits newSplits moves) (hc : Trace a b moves)
    (different : a.shape ≠ b.shape) :
    (oldSplits \ newSplits).card + (newSplits \ oldSplits).card +
      barrierCost a b ≤ moves.length := by
  exact LabeledRF.elrf_certificate hs hc different

theorem lrf_certificate {α : Type*} [DecidableEq α]
    {oldSplits newSplits : Finset α} {initialOnes finalOnes : Nat}
    {moves : List Move} (hs : SplitTrace oldSplits newSplits moves)
    (hc : ColorTrace initialOnes finalOnes moves) :
    (oldSplits \ newSplits).card + finalOnes ≤ moves.length + initialOnes := by
  exact LabeledRF.lrf_certificate hs hc

theorem alternating_barrier (n : Nat) (color : Bool) :
    min (runs false (alternating n color) +
          runs false (alternating n (!color)))
        (runs true (alternating n color) +
          runs true (alternating n (!color))) = n := by
  exact LabeledRF.alternating_barrier n color

theorem alternating_cost (n : Nat) (color : Bool) (hn : 1 ≤ n) :
    caterpillarCost (alternating n color) (alternating n (!color)) = 3 * n - 2 := by
  exact LabeledRF.alternating_cost n color hn

theorem common_star_upper (m i j zero one : Nat)
    (hm : 1 ≤ m) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hib : i ≤ m) (hjb : j ≤ m) (hcounts : zero + one = i + j) :
    (i - 1) + (j - 1) + min zero one ≤ 3 * m - 2 := by
  exact LabeledRF.common_star_upper m i j zero one hm hi hj hib hjb hcounts

theorem elrf_diameter_arithmetic (n : Nat) (hn : 3 ≤ n) :
    3 * (n - 2) - 2 = 3 * n - 8 := by
  exact LabeledRF.elrf_diameter_arithmetic n hn

theorem lrf_diameter_arithmetic (n : Nat) (hn : 3 ≤ n) :
    2 * (n - 2) - 1 = 2 * n - 5 := by
  exact LabeledRF.lrf_diameter_arithmetic n hn

end LabeledRFChallenge
