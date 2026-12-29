module
public import JointPipSMC.Main

public section

namespace JointPipSMCChallenge
open JointPipSMC
open scoped BigOperators

theorem unique_extension_path {A : Type} (k : ℕ) (old new : Alignment A)
    (row : List A) (hold : ∀ col ∈ old, col.length = k ∧ observed col)
    (hnew : ∀ col ∈ new, col.length = k + 1 ∧ observed col)
    (hp : restrictOld new = old) (hr : readNew new = row) :
    ∃! steps, realize k steps old row = some new := by
  exact JointPipSMC.unique_extension_path k old new row hold hnew hp hr

theorem mem_pathsWithPairs (i j r : ℕ) (p : List Step) :
    p ∈ pathsWithPairs i j r ↔ pathSize p = (i,j,r) := by
  exact JointPipSMC.mem_pathsWithPairs i j r p

theorem paths_nodup (i j : ℕ) : (paths i j).Nodup := by
  exact JointPipSMC.paths_nodup i j

theorem table_is_path_sum (w : Weights) (i j r : ℕ) :
    table w i j r =
      ((pathsWithPairs i j r).map (fun path => pathProduct w path 0 0)).sum := by
  exact JointPipSMC.table_is_path_sum w i j r

theorem extension_mass_is_likelihood_sum (w : Weights) (lambda : ℝ) (m l : ℕ) :
    extensionMass w lambda m l =
      ((paths m l).map (extensionScore w lambda)).sum := by
  exact JointPipSMC.extension_mass_is_likelihood_sum w lambda m l

theorem extension_mass_positive (w : Weights) (hw : w.Positive) (lambda : ℝ) (m l : ℕ) :
    0 < extensionMass w lambda m l := by
  exact JointPipSMC.extension_mass_positive w hw lambda m l

theorem traceback_probability (w : Weights) (hw : w.Positive) (lambda : ℝ)
    (m l r : ℕ) (path : List Step) (hp : pathSize path = (m, l, r)) :
    (Real.exp (-lambda) * endpoint w m l r / extensionMass w lambda m l) *
      backward w path.reverse m l r =
        extensionScore w lambda path / extensionMass w lambda m l := by
  exact JointPipSMC.traceback_probability w hw lambda m l r path hp

theorem split_join_inverse :
    Function.LeftInverse join split ∧ Function.RightInverse join split := by
  exact JointPipSMC.split_join_inverse

theorem split_jacobian : |splitMatrix.det| = 1 := by
  exact JointPipSMC.split_jacobian

theorem joint_density_cancellation
    (priorOld priorNew qTree h likelihoodOld likelihoodNew : ℝ)
    (hp : 0 < priorOld) (hq : 0 < qTree) (hh : 0 < h) (hl : 0 < likelihoodOld) :
    (priorOld * likelihoodOld) * qTree * (likelihoodNew / h) *
      incrementalWeight priorOld priorNew qTree h likelihoodOld =
        priorNew * likelihoodNew := by
  exact JointPipSMC.joint_density_cancellation priorOld priorNew qTree h likelihoodOld likelihoodNew hp hq hh hl

end JointPipSMCChallenge
