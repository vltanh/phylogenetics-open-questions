import NonbinaryME.Binary
import NonbinaryME.ConstrainedDefs

namespace NonbinaryME

open scoped BigOperators

/-- A literal loss expansion is the nonnegative least-squares certificate. -/
theorem constrained_loss_gap (s : Split) (hs : s ≠ 2) (y : BinaryEdge → ℝ) :
    loss (fun p => (objectVariance (familyWeights 4) p)⁻¹)
      (quartet (fun _ => 1) 1 2) (binaryMatrix s) y -
    loss (fun p => (objectVariance (familyWeights 4) p)⁻¹)
      (quartet (fun _ => 1) 1 2) (binaryMatrix s) constrainedWitness =
      (∑ p, (objectVariance (familyWeights 4) p)⁻¹ *
        (predict (binaryMatrix s) y p -
         predict (binaryMatrix s) constrainedWitness p) ^ 2) +
        (512 / 33 : ℝ) * y 4 := by
  fin_cases s <;> simp at hs
  all_goals
    simp [loss, predict, objectVariance, familyWeights, leftEnd, rightEnd,
      quartet, binaryMatrix, starMatrix, cutVector, constrainedWitness,
      Fin.sum_univ_succ] <;> ring

/-- Both wrong binary refinements have a nonnegative LS fit shorter than the true tree. -/
theorem nonnegative_binary_witness (s : Split) (hs : s ≠ 2) :
    NonnegativeMinimizes (fun p => (objectVariance (familyWeights 4) p)⁻¹)
      (quartet (fun _ => 1) 1 2) (binaryMatrix s) constrainedWitness ∧
    total constrainedWitness = (164 / 33 : ℝ) ∧ total constrainedWitness < 5 := by
  have hw : ∀ p, 0 ≤ (objectVariance (familyWeights 4) p)⁻¹ := by
    intro p
    exact (inv_pos.mpr (objectVariance_pos _
      (familyWeights_pos 4 (by norm_num)) p)).le
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro e
    fin_cases e <;> norm_num [constrainedWitness]
  · intro y hy
    have hgap := constrained_loss_gap s hs y
    have hsum : 0 ≤ ∑ p, (objectVariance (familyWeights 4) p)⁻¹ *
        (predict (binaryMatrix s) y p -
         predict (binaryMatrix s) constrainedWitness p) ^ 2 := by
      exact Finset.sum_nonneg fun p _ => mul_nonneg (hw p) (sq_nonneg _)
    have hlast : 0 ≤ (512 / 33 : ℝ) * y 4 := mul_nonneg (by norm_num) (hy 4)
    linarith
  · norm_num [total, constrainedWitness, Fin.sum_univ_succ]
  · norm_num [total, constrainedWitness, Fin.sum_univ_succ]

end NonbinaryME
