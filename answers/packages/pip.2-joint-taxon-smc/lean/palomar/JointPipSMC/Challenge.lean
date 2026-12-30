module
public import JointPipSMC.Defs

public section

namespace JointPipSMCChallenge
open JointPipSMC
open scoped BigOperators

theorem unique_extension_path {A : Type} (k : ℕ) (old new : Alignment A)
    (row : List A) (hold : ∀ col ∈ old, col.length = k ∧ observed col)
    (hnew : ∀ col ∈ new, col.length = k + 1 ∧ observed col)
    (hp : restrictOld new = old) (hr : readNew new = row) :
    ∃! steps, realize k steps old row = some new := by
  sorry

theorem mem_pathsWithPairs (i j r : ℕ) (p : List Step) :
    p ∈ pathsWithPairs i j r ↔ pathSize p = (i,j,r) := by
  sorry

theorem paths_nodup (i j : ℕ) : (paths i j).Nodup := by
  sorry

theorem table_is_path_sum (w : Weights) (i j r : ℕ) :
    table w i j r =
      ((pathsWithPairs i j r).map (fun path => pathProduct w path 0 0)).sum := by
  sorry

theorem extension_mass_is_likelihood_sum (w : Weights) (lambda : ℝ) (m l : ℕ) :
    extensionMass w lambda m l =
      ((paths m l).map (extensionScore w lambda)).sum := by
  sorry

theorem extension_mass_positive (w : Weights) (hw : w.Positive) (lambda : ℝ) (m l : ℕ) :
    0 < extensionMass w lambda m l := by
  sorry

theorem traceback_probability (w : Weights) (hw : w.Positive) (lambda : ℝ)
    (m l r : ℕ) (path : List Step) (hp : pathSize path = (m, l, r)) :
    (Real.exp (-lambda) * endpoint w m l r / extensionMass w lambda m l) *
      backward w path.reverse m l r =
        extensionScore w lambda path / extensionMass w lambda m l := by
  sorry

theorem split_join_inverse :
    Function.LeftInverse join split ∧ Function.RightInverse join split := by
  sorry

theorem split_jacobian : |splitMatrix.det| = 1 := by
  sorry

theorem joint_density_cancellation
    (priorOld priorNew qTree h likelihoodOld likelihoodNew : ℝ)
    (hp : 0 < priorOld) (hq : 0 < qTree) (hh : 0 < h) (hl : 0 < likelihoodOld) :
    (priorOld * likelihoodOld) * qTree * (likelihoodNew / h) *
      incrementalWeight priorOld priorNew qTree h likelihoodOld =
        priorNew * likelihoodNew := by
  sorry

end JointPipSMCChallenge
