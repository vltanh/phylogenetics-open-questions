module

public import NNISPRGap.Model
public import NNISPRGap.Resample

@[expose] public noncomputable section

namespace NNISPRGap

open scoped Classical

/-- **Equation 7** (`eq:merge`). Distribution of the sum of independent JC increments. -/
theorem sum_increments (p r : ℝ) (h : Letter → ℝ) :
    (∑ u, change p u * ∑ v, change r v * h (u + v)) = ∑ t, change (merged p r) t * h t := by
  norm_num [Letter, change, merged, Fintype.sum_prod_type, Fin.sum_univ_two,
    Prod.ext_iff, Prod.mk_add_mk]
  ring

theorem merged_range {p r : ℝ} (hp : p ∈ Set.Icc (0:ℝ) (3/4))
    (hr : r ∈ Set.Icc (0:ℝ) (3/4)) :
    max p r ≤ merged p r ∧ merged p r ≤ min (3/4) (p+r) := by
  unfold merged
  refine ⟨max_le ?_ ?_, le_min ?_ ?_⟩
  · linarith only [mul_nonneg (sub_nonneg.mpr hp.2) hr.1]
  · linarith only [mul_nonneg hp.1 (sub_nonneg.mpr hr.2)]
  · linarith only [mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hr.2)]
  · linarith only [mul_nonneg hp.1 hr.1]

end NNISPRGap
