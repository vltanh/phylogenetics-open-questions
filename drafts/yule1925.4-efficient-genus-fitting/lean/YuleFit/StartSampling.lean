module
public import YuleFit.SummarySampling
@[expose] public noncomputable section
namespace YuleFit
open scoped Topology
open MeasureTheory ProbabilityTheory Filter

/-- Root-n control of the actual moment start under the actual ordered-sample law. -/
lemma start_rootn_tight (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ) (η : ℝ) (hη : 0<η) :
    ∃ K : ℝ,0<K ∧ ∀ᶠ n : ℕ in atTop,(sampleLaw t ρ ht hρ n).real
      {w | K < Real.sqrt n*‖start w-(t,ρ)‖}<η := by
  obtain ⟨C,hC,localBound⟩ := exists_moment_start_bound t ρ ht hρ
  obtain ⟨r,hr,ballBound⟩ := Metric.mem_nhds_iff.mp localBound
  let V := variance (fun k => summary k 0) (observationLaw t ρ ht hρ)+
    variance (fun k => summary k 1) (observationLaw t ρ ht hρ)
  have v0 : 0≤V := add_nonneg (variance_nonneg _ _) (variance_nonneg _ _)
  let R := 1+2*V/η
  have r1 : 1≤R := by
    dsimp [R]
    exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (by norm_num) v0) hη.le)
  have rpos : 0<R := zero_lt_one.trans_le r1
  have product : (η/2)*R=V+η/2 := by dsimp [R]; field_simp [hη.ne']; ring
  have small : V/R^2<η/2 := by
    apply (div_lt_iff₀ (sq_pos_of_pos rpos)).mpr
    have inc : R≤R^2 := by simpa only [pow_one] using pow_le_pow_right₀ r1 (by norm_num : 1≤2)
    have multiply := mul_le_mul_of_nonneg_left inc (half_pos hη).le
    rw [product] at multiply
    linarith
  refine ⟨C*R,mul_pos hC rpos,?_⟩
  have nearLimit := summary_law_of_large_numbers t ρ ht hρ (r/2) (half_pos hr)
  filter_upwards [nearLimit.eventually (Iio_mem_nhds (half_pos hη)),eventually_ge_atTop 1] with n hnear hn
  have subset : {w : Fin n → ℕ | C*R < Real.sqrt n*‖start w-(t,ρ)‖} ⊆
      {w | r/2 < ‖empiricalSummary w-momentMap (parameterCoordinates (t,ρ))‖} ∪
      {w | R < Real.sqrt n*‖empiricalSummary w-momentMap (parameterCoordinates (t,ρ))‖} := by
    intro w hw
    change C*R < Real.sqrt n*‖start w-(t,ρ)‖ at hw
    change (r/2 < ‖empiricalSummary w-momentMap (parameterCoordinates (t,ρ))‖) ∨
      (R < Real.sqrt n*‖empiricalSummary w-momentMap (parameterCoordinates (t,ρ))‖)
    by_cases bad : r/2 < ‖empiricalSummary w-momentMap (parameterCoordinates (t,ρ))‖
    · exact Or.inl bad
    · right
      by_contra smallSummary
      have inside : empiricalSummary w ∈ Metric.ball (momentMap (parameterCoordinates (t,ρ))) r := by
        rw [Metric.mem_ball,dist_eq_norm]
        exact (le_of_not_gt bad).trans_lt (half_lt_self hr)
      have bound := ballBound inside n w rfl
      have scaled : Real.sqrt n*‖start w-(t,ρ)‖≤C*R := by
        calc
          _ ≤ Real.sqrt n*(C*‖empiricalSummary w-momentMap (parameterCoordinates (t,ρ))‖) :=
            mul_le_mul_of_nonneg_left bound (Real.sqrt_nonneg _)
          _ = C*(Real.sqrt n*‖empiricalSummary w-momentMap (parameterCoordinates (t,ρ))‖) := by ring
          _ ≤ C*R := mul_le_mul_of_nonneg_left (le_of_not_gt smallSummary) hC.le
      exact not_lt_of_ge scaled hw
  calc
    _ ≤ (sampleLaw t ρ ht hρ n).real
        ({w | r/2 < ‖empiricalSummary w-momentMap (parameterCoordinates (t,ρ))‖} ∪
        {w | R < Real.sqrt n*‖empiricalSummary w-momentMap (parameterCoordinates (t,ρ))‖}) := measureReal_mono subset
    _ ≤ (sampleLaw t ρ ht hρ n).real {w | r/2 < ‖empiricalSummary w-momentMap (parameterCoordinates (t,ρ))‖}+
        (sampleLaw t ρ ht hρ n).real {w | R < Real.sqrt n*‖empiricalSummary w-momentMap (parameterCoordinates (t,ρ))‖} :=
      measureReal_union_le _ _
    _ ≤ (sampleLaw t ρ ht hρ n).real {w | r/2 < ‖empiricalSummary w-momentMap (parameterCoordinates (t,ρ))‖}+V/R^2 :=
      add_le_add le_rfl (summary_scaled_chebyshev t ρ ht hρ n (by omega) R rpos)
    _ < η := by linarith

end YuleFit
