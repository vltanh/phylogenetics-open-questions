import CoalescentPCA.Algebra

noncomputable section
namespace CoalescentPCA

/-- The coalescent parameter relation supplies the exact exponential bounds. -/
theorem coalescent_exp_bounds (T : ℝ) (hT : 0 ≤ T) :
    0 < Real.exp (-T) ∧ Real.exp (-T) ≤ 1 := by
  constructor
  · exact Real.exp_pos _
  · exact (Real.exp_le_one_iff).2 (by linarith)

theorem critical_exponential : Real.exp (-Real.log (4 / 3 : ℝ)) = 3 / 4 := by
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4 / 3)]
  norm_num

/-- The familiar majority threshold is instantiated in the actual exponential MSC
parameter, rather than being treated as an independent symbolic input. -/
theorem coalescent_majority_threshold (T : ℝ) :
    (1 / 2 : ℝ) < conMoment T (Real.exp (-T)) 0 ↔ Real.log (4 / 3 : ℝ) < T := by
  rw [majority_threshold, ← critical_exponential, Real.exp_lt_exp]
  constructor <;> intro h <;> linarith

theorem coalescent_concordant_preference (T : ℝ) (hT : 0 < T) :
    disMoment (Real.exp (-T)) 2 < conMoment T (Real.exp (-T)) 2 := by
  exact concordant_second_strict T (Real.exp (-T)) hT (coalescent_exp_bounds T hT.le).2

theorem actual_critical_jump_positive :
    criticalOriginValue (Real.log (4 / 3 : ℝ)) <
      criticalMajorityValue (Real.log (4 / 3 : ℝ)) := by
  exact critical_score_jump_positive _ (Real.log_pos (by norm_num : (1 : ℝ) < 4 / 3)).le

end CoalescentPCA
end
