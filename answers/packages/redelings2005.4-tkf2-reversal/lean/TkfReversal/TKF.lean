import TkfReversal.Fragments

noncomputable section
open scoped BigOperators Classical

namespace TkfReversal

theorem rates_deletion_pos (p : Rates) : 0 < p.deletion := by
  exact lt_trans p.insertion_pos p.insertion_lt_deletion

theorem tkf_balance_identity (p : Rates) :
    beta p = rho p * (1 - alpha p) * kappa p := by
  by_cases ht : p.duration = 0
  · simp [beta, alpha, kappa, ht]
  · have htpos : 0 < p.duration := by
      by_contra hn
      exact ht (le_antisymm (le_of_not_gt hn) p.duration_nonneg)
    have hapos : alpha p < 1 := by
      apply Real.exp_lt_one_iff.2
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos (rates_deletion_pos p)) htpos
    have hInsertion : p.insertion ≠ 0 := ne_of_gt p.insertion_pos
    have hDeletion : p.deletion ≠ 0 := ne_of_gt (rates_deletion_pos p)
    have hOneMinusAlpha : 1 - alpha p ≠ 0 := ne_of_gt (sub_pos.mpr hapos)
    have hcancel (b : ℝ) :
        b = (p.insertion / p.deletion) * (1 - alpha p) *
          (p.deletion * b / (p.insertion * (1 - alpha p))) := by
      field_simp [hInsertion, hDeletion, hOneMinusAlpha]
      <;> ring
    simpa only [rho, kappa, if_neg ht] using hcancel (beta p)

theorem fragmentKernel_balanced (p : Rates) : Balanced (fragmentKernel p) := by
  have hb := tkf_balance_identity p
  refine ⟨?_, ?_⟩
  · simp only [fragmentKernel, ordinaryRow, deletedRow]
    rw [hb]
    ring
  · intro left right
    cases left <;> cases right <;>
      simp only [leftEntry, rightExit, Bool.false_eq_true, if_false, if_true,
        fragmentKernel, ordinaryRow, deletedRow] <;>
      rw [hb] <;> ring

theorem tkf2Kernel_balanced (p : Rates) : Balanced (tkf2Kernel p) := by
  exact geometricLift_balanced (fragmentKernel p) (fragmentKernel_balanced p) p.continuation

theorem tkf2_profile_reversal (p : Rates) (A : Profile) :
    profileWeight (tkf2Kernel p) (reverseProfile A) = profileWeight (tkf2Kernel p) A := by
  exact profileWeight_reversal (tkf2Kernel p) (tkf2Kernel_balanced p) A

theorem tkf2_marginal_reversal (p : Rates) (A : Profile) :
    fragmentMarginal (fragmentKernel p) p.continuation (profileWord (reverseProfile A)) =
      fragmentMarginal (fragmentKernel p) p.continuation (profileWord A) := by
  rw [tkf2_hidden_fragment_formula, tkf2_hidden_fragment_formula, tkf2_profile_reversal]

end TkfReversal
