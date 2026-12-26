import BlockFactors.Defs

noncomputable section

set_option autoImplicit false

namespace BlockFactorsChallenge

open BlockFactors

open scoped BigOperators

/-- Agreement of ordered projections is sufficient and necessary for gluing two scopes. -/
theorem glueScopes (U W : Finset Row) (length : Row → ℕ) (A B : BlockFactors.Alignment)
    (hA : WellFormed U length A) (hB : WellFormed W length B) :
    (∃ C, WellFormed (U ∪ W) length C ∧ project U C = A ∧ project W C = B) ↔
      project (U ∩ W) A = project (U ∩ W) B := by
  sorry

/-- Conditioned bag summaries add through a common ordered separator trace. -/
theorem combineConditional {d : ℕ} (U W : Finset Row) (length : Row → ℕ)
    (left right : BlockFactors.Alignment → Vec d) (trace : BlockFactors.Alignment) (x : Vec d) :
    (∃ C, WellFormed (U ∪ W) length C ∧ project (U ∩ W) C = trace ∧
      x = left (project U C) + right (project W C)) ↔
    (∃ A B, WellFormed U length A ∧ WellFormed W length B ∧
      project (U ∩ W) A = trace ∧ project (U ∩ W) B = trace ∧ x = left A + right B) := by
  sorry

/-- If no cycle is split, finite attainable summary sets already add before convexifying. -/
theorem unsplitSummarySets {d k : ℕ} (E : EdgeSet) (group : Fin k → EdgeSet)
    (hEdges : ∀ e ∈ E, e.1 < e.2) (hPart : GroupPartition E group) (hCycles : Unsplit E group)
    (length : Row → ℕ) (feature : Edge → BlockFactors.Alignment → Vec d) :
    summaries length feature E = minkowski (fun i => summaries length feature (group i)) := by
  sorry

/-- Convexification commutes with the independent sum. -/
theorem convexifyMinkowski {d k : ℕ} (pieces : Fin k → Set (Vec d)) :
    convexHull ℝ (minkowski pieces) = minkowski (fun i => convexHull ℝ (pieces i)) := by
  sorry

/-- Every choice of local support maximizers gives a global support maximizer. -/
theorem faceOfMinkowski {d k : ℕ} (pieces : Fin k → Set (Vec d)) (w : Vec d) :
    exposed (minkowski pieces) w = minkowski (fun i => exposed (pieces i) w) := by
  sorry

/-- A split cycle gives a true support gap with the common affine score and positive weights. -/
theorem splitCycleGap {k : ℕ} (E : EdgeSet) (group : Fin k → EdgeSet)
    (hEdges : ∀ e ∈ E, e.1 < e.2) (hPart : GroupPartition E group)
    (cycle : List Row) (hCycle : SimpleCycle E cycle)
    (hSplit : ∀ i, ¬ cycleEdges cycle ⊆ group i) :
    ∃ (seq : Row → List Bool) (weight : Edge → ℝ) (localAlignments : Fin k → BlockFactors.Alignment),
      (∀ row, 1 ≤ (seq row).length ∧ (seq row).length ≤ 2) ∧
      (∀ e ∈ E, 0 < weight e) ∧
      (∀ i, WellFormed (graphRows (group i)) (fun row => (seq row).length) (localAlignments i)) ∧
      (∀ A, WellFormed (graphRows E) (fun row => (seq row).length) A →
        affineSummary seq weight E A <
          ∑ i, affineSummary seq weight (group i) (localAlignments i)) := by
  sorry

/-- The full cycle criterion for universal Minkowski factorization. -/
theorem universalFactorization {k : ℕ} (E : EdgeSet) (group : Fin k → EdgeSet)
    (hEdges : ∀ e ∈ E, e.1 < e.2) (hPart : GroupPartition E group) :
    Unsplit E group ↔
      ∀ (d : ℕ) (length : Row → ℕ) (feature : Edge → BlockFactors.Alignment → Vec d),
        convexHull ℝ (summaries length feature E) =
          minkowski (fun i => convexHull ℝ (summaries length feature (group i))) := by
  sorry

end BlockFactorsChallenge
