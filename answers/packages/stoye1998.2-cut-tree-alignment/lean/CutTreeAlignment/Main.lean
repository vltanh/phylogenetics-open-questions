import CutTreeAlignment.Defs

open scoped BigOperators
open CutTreeAlignment

namespace CutTreeAlignmentChallenge

variable {k q : ℕ} {A V : Type*} [Fintype A] [Fintype V]
variable (T : LeafGraph k V) (metric : SymbolMetric A)

/-- Proposition 1, the strict measures and row invariant at a chosen split. -/
theorem split_decreases (rows : Rows k A) (cut : Fin k → ℕ) (i : Fin k)
    (hbound : ∀ j, cut j ≤ (rows j).length)
    (hinside : 0 < cut i ∧ cut i < (rows i).length) :
    residues (prefix rows cut) < residues rows ∧
      residues (suffix rows cut) < residues rows ∧
      ∀ j, prefix rows cut j ++ suffix rows cut j = rows j := by
  sorry

/-- Proposition 1, a finite DCA plan exists and any such plan has the stated invariants. -/
theorem dca_terminates (rows : Rows k A) (B : ℕ) (hB : 0 < B) :
    (∃ blocks, DcaPlan metric B rows blocks) ∧
      ∀ blocks, DcaPlan metric B rows blocks →
        (∀ block ∈ blocks, ∀ i, (block i).length ≤ B) ∧
        ∀ i, (blocks.map (fun block => block i)).flatten = rows i := by
  sorry

/-- Theorem 2, attainment of the unrestricted score on each block. -/
theorem block_optimum_attained (rows : Rows k A) :
    ∃ cols, Aligns rows cols ∧ score T metric cols = optimum T metric rows := by
  sorry

/-- Theorem 2, the empty-prefix base case. -/
theorem empty_prefix_score (rows : Rows k A) :
    optimum T metric (prefix rows (fun _ => 0)) = 0 := by
  sorry

/-- Theorem 2, tracing the final column gives the predecessor recurrence. -/
theorem prefix_score_recurrence (rows : Rows k A) (p : Fin k → ℕ)
    (hpos : ∃ i, 0 < p i) (hbound : ∀ i, p i ≤ (rows i).length) :
    optimum T metric (prefix rows p) =
      sInf {n | ∃ U : Finset (Fin k), consumes p U ∧
        n = optimum T metric (prefix rows (previous p U)) +
          columnCost T metric (lastColumn rows p U)} := by
  sorry

/-- Theorem 2, cutting a column-additive tree alignment into prescribed row blocks. -/
theorem exact_block_decomposition (blocks : Fin q → Rows k A) :
    cutOptimum T metric blocks = ∑ b, optimum T metric (blocks b) ∧
      ∃ cols, CutAligns blocks cols ∧ score T metric cols = cutOptimum T metric blocks := by
  sorry

/-- Proposition 3, the fractional packing lower bound for leaf paths. -/
theorem pair_packing_bound (blocks : Fin q → Rows k A) (pairs : Finset (Fin k × Fin k))
    (path : Fin k × Fin k → List V) (weight : Fin k × Fin k → ℝ)
    (hordered : ∀ p ∈ pairs, p.1 < p.2)
    (hnonneg : ∀ p ∈ pairs, 0 ≤ weight p)
    (hpath : ∀ p ∈ pairs, IsPath T (path p) (T.leaf p.1) (T.leaf p.2))
    (hcapacity : ∀ e ∈ T.edges,
      (∑ p ∈ edgePairs pairs path e, weight p) ≤ 1) :
    (∑ p ∈ pairs, weight p * ∑ b,
      (pairDistance metric (blocks b p.1) (blocks b p.2) : ℝ)) ≤
      (cutOptimum T metric blocks : ℝ) := by
  sorry

/-- Theorem 4, pruning and the strict descent certificate for arbitrary neighborhoods. -/
theorem descent_stopping {I : Type*} (tree : I → LeafGraph k V)
    (blocks : Fin q → Rows k A) (neighbor : I → I → Prop)
    (bound : I → ℕ) (start : I) (moves : List I) (last : I)
    (hbound : ∀ candidate, bound candidate ≤ cutOptimum (tree candidate) metric blocks)
    (hwalk : IsDescentWalk (fun c => cutOptimum (tree c) metric blocks) neighbor start moves)
    (hlast : (start :: moves).getLast? = some last)
    (hstopped : ∀ candidate, neighbor last candidate →
      bound candidate < cutOptimum (tree last) metric blocks →
      cutOptimum (tree last) metric blocks ≤ cutOptimum (tree candidate) metric blocks) :
    moves.length ≤ cutOptimum (tree start) metric blocks ∧
      (∃ cols, CutAligns blocks cols ∧
        score (tree last) metric cols = cutOptimum (tree last) metric blocks) ∧
      ∀ candidate, neighbor last candidate →
        cutOptimum (tree last) metric blocks ≤ cutOptimum (tree candidate) metric blocks := by
  sorry

/-- Example 5, exact scores and presented optimal alignments at both quartet topologies. -/
theorem quartet_change :
    DcaPlan toyMetric 2 toyRows (List.ofFn toyBlocks) ∧
    CutAligns toyBlocks toyStartAlignment ∧ CutAligns toyBlocks toyMovedAlignment ∧
    score toyTree toyMetric toyStartAlignment = cutOptimum toyTree toyMetric toyBlocks ∧
    score toyMoved toyMetric toyMovedAlignment = cutOptimum toyMoved toyMetric toyBlocks ∧
    cutOptimum toyTree toyMetric toyBlocks = 4 ∧ cutOptimum toyMoved toyMetric toyBlocks = 3 ∧
    toyStartAlignment ≠ toyMovedAlignment := by
  sorry

end CutTreeAlignmentChallenge
