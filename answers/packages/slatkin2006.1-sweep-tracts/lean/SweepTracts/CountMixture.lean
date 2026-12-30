module

public import SweepTracts.RapidDefs

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts


/-- `thm:window` Normalized marker prediction from the fixation-weighted failure probabilities. -/
theorem conditional_failure {Ω A : Type*} [Fintype Ω] [Fintype A] [DecidableEq A]
    (B J : ℕ) (μ : Ω → ℝ) (K : Ω → ℕ → ℕ) (g : Ω → ℕ → A → Bool)
    (x y : Ω → A) (t v : ℝ) (hv : 0 < v)
    (h : 0 < ∑ o, fixedWeight (Fintype.card A) μ K o) :
    let ν := fixedWeight (Fintype.card A) μ K
    let F := fun o => selectedFailure t (g o) B (x o) (y o)
    normalizedGain (speciesMatch v J (v^B))
      ((∑ o, ν o * speciesMatch v J (F o)) / (∑ o, ν o)) =
        residualGain B μ K g x y t v := by
  let ν := fixedWeight (Fintype.card A) μ K
  change 0 < ∑ o, ν o at h
  dsimp only [normalizedGain,speciesMatch,residualGain]
  simp_rw [mul_sub,mul_one,Finset.sum_sub_distrib,mul_left_comm (fixedWeight _ _ _ _) (2/3*v^J),
    ← Finset.mul_sum,sub_sub_cancel]
  have h' : 0 < ∑ o, fixedWeight (Fintype.card A) μ K o := h
  field_simp
  ring

end SweepTracts
