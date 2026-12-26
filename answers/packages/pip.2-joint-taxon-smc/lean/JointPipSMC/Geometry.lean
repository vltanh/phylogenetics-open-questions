module
public import JointPipSMC.Defs

public section

namespace JointPipSMC

theorem split_join_inverse :
    Function.LeftInverse join split ∧ Function.RightInverse join split := by
  constructor <;> rintro ⟨a,b,c⟩ <;> simp [split, join]

theorem split_jacobian : |splitMatrix.det| = 1 := by
  norm_num [splitMatrix, Matrix.det_fin_three]

/-- Pointwise change-of-measure cancellation for a tree and its new alignment row. -/
theorem joint_density_cancellation
    (priorOld priorNew qTree h likelihoodOld likelihoodNew : ℝ)
    (hp : 0 < priorOld) (hq : 0 < qTree) (hh : 0 < h) (hl : 0 < likelihoodOld) :
    (priorOld * likelihoodOld) * qTree * (likelihoodNew / h) *
      incrementalWeight priorOld priorNew qTree h likelihoodOld =
        priorNew * likelihoodNew := by
  unfold incrementalWeight
  field_simp

end JointPipSMC
