module

public import Fragmentation.Calendar

@[expose] public section

noncomputable section
open Finset

namespace Fragmentation

/-- `ex:weights` Equal counts in one gene tree can have different root probabilities. -/
theorem unequal_weights :
    afterTwo sourceTree balanced ∧ afterTwo sourceTree combTree ∧
    counts [balanced] = counts [combTree] ∧
    fineBranch 3 (fun r => history 0 r.sum) completed [balanced] = 2/18 ∧
    fineBranch 3 (fun r => history 0 r.sum) completed [combTree] = 1/18 := by
  have h (T : Shape) (ht : T.size = 4) :
      fineBranch 3 (fun r => history 0 r.sum) completed [T] =
        (T.hist : ℝ) * (1/18) := by
    rw [completed_lift, branch_transfer, lift, counts_cons, ht, counts_nil,
      single_root 4 3 (by decide) (by decide), weight_cons, weight_nil, mul_one]
    congr 1
    norm_num [prod_range_succ, pairs, Nat.choose]
  refine ⟨⟨.fork cherry triple, ?_, ?_⟩, ⟨.fork cherry triple, ?_, ?_⟩, rfl, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · rw [h balanced rfl, show balanced.hist = 2 by decide]
    norm_num
  · rw [h combTree rfl, show combTree.hist = 1 by decide]
    norm_num

end Fragmentation
