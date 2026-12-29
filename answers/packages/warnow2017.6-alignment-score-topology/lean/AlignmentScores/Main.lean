import AlignmentScores.Defs

open scoped BigOperators

noncomputable section

namespace AlignmentScores

attribute [local instance] Classical.propDecidable

/-- The exact upper and lower pairwise-recovery bounds for a gapless reference. -/
theorem score_triangle {n d : ℕ} (a : Placement n d) (hn : 4 ≤ n) (hd : 0 < d) :
    0 ≤ colScore a ∧ colScore a ≤ pairRecall a ∧
      pairRecall a ≤ colScore a + (1 - colScore a) * ((n : ℝ) - 2) / n := by
  sorry

/-- Any point of the triangle can be approached with either chosen optimal tree. -/
theorem score_topology_construction {n : ℕ}
    (t₀ t₁ : Tree n) (h₀ : t₀.valid) (h₁ : t₁.valid) (hn : 4 ≤ n)
    (c r ε : ℝ) (hc : 0 ≤ c) (hcr : c ≤ r)
    (hr : r ≤ c + (1 - c) * ((n : ℝ) - 2) / n) (he : 0 < ε) :
    ∃ (d : ℕ) (data : Fin n → Fin d → Fin 4) (a : Placement n d),
      0 < d ∧ |colScore a - c| < ε ∧ |pairRecall a - r| < ε ∧
      |pairPrecision a - r| < ε ∧
      UniqueMinTopology t₀ (fun t => alignmentParsimony t (gaplessColumns data)) ∧
      UniqueMinTopology t₁ (fun t => alignmentParsimony t (placedColumns data a)) ∧
      UniqueMinTopology t₀ (fun t => jcNegLogOpt t (gaplessColumns data)) ∧
      UniqueMinTopology t₁ (fun t => jcNegLogOpt t (placedColumns data a)) := by
  sorry

/-- Complete and incomplete constant characters have no topological parsimony signal. -/
theorem constant_parsimony {n r : ℕ} (t : Tree n) (ht : t.valid)
    (f : Column n r) (x : Fin r) (hf : ∀ i, f i = none ∨ f i = some x) :
    siteParsimony t f = 0 := by
  sorry

/-- Constant-site padding under common-mechanism Jukes--Cantor likelihood. -/
theorem constant_padding_likelihood {n : ℕ} (t : Tree n) (ht : t.valid)
    (columns : List (Column n 4)) (x : Fin 4) (m₀ : ℕ) :
    ∃ (C : ℝ) (cutoff : ℕ), ∀ (m : ℕ) (boundary : List (Column n 4)),
      cutoff ≤ m → 3 ≤ m → boundary.length ≤ m₀ →
      (∀ f ∈ boundary, ∃ state, ∀ i, f i = none ∨ f i = some state) →
      |jcNegLogOpt t (List.replicate m ((fun _ => some x) : Column n 4) ++ columns ++ boundary)
        - (m : ℝ) * Real.log 4
        - (alignmentParsimony t columns : ℝ) * Real.log m|
        ≤ C * (1 + Real.log (Real.log m)) := by
  sorry

/-- Missed full binary splits contribute to parsimony excess. -/
theorem split_error_bound {n r : ℕ} (t u : Tree n) (ht : t.valid) (hu : u.valid)
    (anchor : Fin n) (columns : List (Column n r)) (z : ℕ)
    (h : alignmentParsimony u columns ≤ alignmentParsimony t columns + z) :
    (∑ s ∈ (referenceSplits t anchor).filter (fun side => ¬ displays u side),
      supportCount columns s) ≤
      alignmentParsimony t columns - (columns.map observedLower).sum + z := by
  classical
  sorry

end AlignmentScores
