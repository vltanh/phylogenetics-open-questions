module

public import ReversibleGamma.Defs

@[expose] public noncomputable section

namespace ReversibleGamma

/-- Path union length by edge cuts. Paper `eq:forest`. -/
theorem forestLength_is_cut_sum (g : Geometry) (j : Part) :
    forestLength g j = ∑ i : Fin 5, if required j i then ![g.a,g.b,g.c,g.d,g.e] i else 0 := by
  fin_cases j <;> simp [forestLength, Fin.sum_univ_succ, required, shore, rep, Fin.exists_fin_succ, add_assoc]

/-- Connectivity probabilities as sums over coarsenings. Paper `eq:forest`. -/
theorem cumulative_is_connectivity (w : Part → ℝ) (j : Part) :
    cumulative w j = ∑ k : Part, if refines j k then w k else 0 := by
  fin_cases j <;> simp [cumulative, Fin.sum_univ_succ, refines, rep, Fin.forall_fin_succ, add_assoc]

set_option maxRecDepth 4096 in
theorem exact_cumulative (w : Part → ℝ) : exactWeights (cumulative w) = w := by
  funext i; fin_cases i <;> simp [cumulative, exactWeights] <;> ring

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
/-- Every equivalence partition encoded by its least block representatives
occurs in the table used by the coloring map.  Paper `lem:color`. -/
theorem partitions_complete : ∀ v : Leaf → Leaf, (∀ l, v l ≤ l ∧ v (v l) = v l) →
    ∃ j, rep j = v := by
  decide

end ReversibleGamma
