module

public import MRPPhase.Model

@[expose] public section

namespace MRPPhase

open Filter
open scoped BigOperators Topology

theorem tree_nonempty {m : ℕ} (Y : Leaves m) : Nonempty (MRPPhase.Tree Y) := by
  sorry

theorem source_probability_sum {m : ℕ} (s : ErrorSchedule m) (truth : Candidate m)
    (i : ℕ) :
    ∑ a, sourceProbability s truth i a = 1 := by
  sorry

theorem profile_probability_sum {m n : ℕ} (s : ErrorSchedule m) (truth : Candidate m) :
    ∑ inputs : Samples s n, profileMass s truth inputs = 1 := by
  sorry

theorem profile_centered_second {m n : ℕ} (s : ErrorSchedule m) (truth rival : Candidate m) :
    (∑ u : Samples s n, profileMass s truth u *
      (profileGap s truth rival u - cumMean s truth rival n)^2) = cumVar s truth rival n := by
  sorry

theorem pair_loss_probability_bound {m n : ℕ} (s : ErrorSchedule m) (truth rival : Candidate m)
    (hp : 0 < cumMean s truth rival n) :
    1 - pairWin s truth rival n ≤ cumVar s truth rival n / (cumMean s truth rival n)^2 := by
  sorry

theorem opt_probability_union_bound {m n : ℕ} (s : ErrorSchedule m) (truth : Candidate m) :
    1 - optProbability s truth true n ≤
      ∑ rival ∈ Finset.univ.erase truth, (1 - pairWin s truth rival n) := by
  sorry

theorem moment_condition_sufficient {m : ℕ} (s : ErrorSchedule m) (truth : Candidate m)
    (hmean : ∀ rival : Candidate m, rival ≠ truth →
      Tendsto (fun n => cumMean s truth rival n /
        (1 + Real.sqrt (cumVar s truth rival n))) atTop atTop) :
    consistent s truth := by
  sorry

theorem refinement_weight {m : ℕ} (Y : Leaves m) (truth : MRPPhase.Tree Y) (S : Splits m) (q : ℝ) :
    splitWeight Y truth S q =
      ∑ U : MRPPhase.Tree Y, if S ⊆ U.val then q^(U.val ∩ truth.val).card else 0 := by
  sorry

theorem phase_polynomial_strict_mono : StrictMonoOn phasePolynomial (Set.Ici (1 : ℝ)) := by
  sorry

theorem unique_critical_root :
    1 < criticalQ ∧ phasePolynomial criticalQ = 0 ∧
      ∀ q : ℝ, 1 < q → phasePolynomial q = 0 → q = criticalQ := by
  sorry

theorem phase_polynomial_sign (q : ℝ) (hq : 1 ≤ q) :
    (phasePolynomial q < 0 ↔ q < criticalQ) ∧ (0 < phasePolynomial q ↔ criticalQ < q) := by
  sorry

theorem critical_root_bracket :
    (149203 : ℝ) / 100000 < criticalQ ∧ criticalQ < (149204 : ℝ) / 100000 := by
  sorry

end MRPPhase
