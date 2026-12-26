module

public import Bicomb.Model

@[expose] public noncomputable section

namespace Bicomb

open scoped Classical BigOperators

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
set_option cbv.maxSteps 10000000

private theorem quartet_sorted :
    quartetLabels.sort (· ≤ ·) = [0, 1, 2, 3] := by
  have hs : ([0, 1, 2, 3] : List ℕ).SortedLT := by decide
  exact hs.sort_toFinset

private theorem five_sorted :
    fiveLabels.sort (· ≤ ·) = [0, 1, 2, 3, 4] := by
  have hs : ([0, 1, 2, 3, 4] : List ℕ).SortedLT := by decide
  exact hs.sort_toFinset

theorem marked_witnesses :
    markedLaw quartetLabels balanced = 1 / 15 ∧ markedLaw fiveLabels giraffe = 0 := by
  have hbal : eventCount (histories quartetLabels) (fun w => tree w = balanced) = 8 := by
    simp only [histories, quartet_sorted]
    cbv
  have hg : eventCount (histories fiveLabels) (fun w => tree w = giraffe) = 0 := by
    simp only [histories, five_sorted]
    cbv
  have h4 : (histories quartetLabels).length = 120 := by norm_num [histories, quartet_sorted, List.length_permutations, Nat.factorial_succ]
  have h5 : (histories fiveLabels).length = 720 := by norm_num [histories, five_sorted, List.length_permutations, Nat.factorial_succ]
  norm_num [markedLaw, uniformMass, hbal, hg, h4, h5]

theorem comb_not_balanced : combLaw quartetLabels balanced = 0 := by
  have hbal : eventCount ((quartetLabels.sort (· ≤ ·)).permutations)
      (fun w => comb w = balanced) = 0 := by
    rw [quartet_sorted]
    cbv
  simp [combLaw, uniformMass, hbal]

private theorem binary_giraffe : Binary fiveLabels giraffe := by
  let left := Binary.node (Binary.leaf 0) (Binary.leaf 1) (by decide)
  let right := Binary.node (Binary.leaf 2) (Binary.leaf 3) (by decide)
  let quart := Binary.node left right (by decide)
  have g := Binary.node (Binary.leaf 4) quart (by decide)
  convert g using 1 <;> decide

theorem classical_giraffe_witnesses :
    pdaLaw fiveLabels giraffe = 1 / 105 ∧ yuleLaw fiveLabels giraffe = 1 / 90 := by
  have hcard : fiveLabels.card = 5 := by decide
  have hy : ((giraffe.filter fun u => 1 < u.card).prod fun u => (u.card-1 : ℕ)) = 12 := by decide
  norm_num [pdaLaw, yuleLaw, binary_giraffe, hcard, hy, Finset.prod_range_succ]

end Bicomb
