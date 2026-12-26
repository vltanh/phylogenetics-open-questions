module
public import YuleFit.SampleMoments
public import YuleFit.StartInverse
@[expose] public noncomputable section
namespace YuleFit
open scoped BigOperators Topology
open MeasureTheory ProbabilityTheory Filter

lemma summary_memLp (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ) (i : Fin 2) :
    MemLp (fun k => summary k i) 2 (observationLaw t ρ ht hρ) := by
  obtain ⟨ha,hb⟩ := cutoff_valid t ht
  exact linear_growth_memLp _ _ ha hb (one_div_pos.mpr hρ) _ (summary_growth i)

lemma summary_integral (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ) (i : Fin 2) :
    (∫ k,summary k i ∂observationLaw t ρ ht hρ)=means t ρ i := by
  obtain ⟨ha,hb⟩ := cutoff_valid t ht
  have hθ : 0<1/ρ := one_div_pos.mpr hρ
  change (∫ k,summary k i ∂(genusPMF _ _ ha hb hθ).toMeasure)=_
  rw [genus_integral _ _ ha hb hθ _ (genus_integrable_linear _ _ ha hb hθ _ (summary_growth i))]
  simpa only [means,smul_eq_mul,mul_comm] using summary_expectation _ _ ha hb hθ i

lemma summary_error_norm {n : ℕ} (w : Fin n → ℕ) (t ρ : ℝ) :
    ‖empiricalSummary w-momentMap (parameterCoordinates (t,ρ))‖=
      max |emp w (fun k => summary k 0)-means t ρ 0|
        |emp w (fun k => summary k 1)-means t ρ 1| := by
  rw [Prod.norm_def]
  rfl

lemma summary_scaled_chebyshev (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ)
    (n : ℕ) (hn : 0<n) (K : ℝ) (hK : 0<K) :
    (sampleLaw t ρ ht hρ n).real {w | K < Real.sqrt n*
      ‖empiricalSummary w-momentMap (parameterCoordinates (t,ρ))‖}≤
      (variance (fun k => summary k 0) (observationLaw t ρ ht hρ)+
        variance (fun k => summary k 1) (observationLaw t ρ ht hρ))/K^2 := by
  have events : {w : Fin n → ℕ | K < Real.sqrt n*‖empiricalSummary w-momentMap (parameterCoordinates (t,ρ))‖}=
      {w | K < |Real.sqrt n*(emp w (fun k => summary k 0)-means t ρ 0)|} ∪
      {w | K < |Real.sqrt n*(emp w (fun k => summary k 1)-means t ρ 1)|} := by
    ext w
    change (K < Real.sqrt n*‖empiricalSummary w-momentMap (parameterCoordinates (t,ρ))‖) ↔ _
    rw [summary_error_norm,mul_max_of_nonneg _ _ (Real.sqrt_nonneg _)]
    simp only [lt_max_iff,Set.mem_union,Set.mem_setOf_eq,abs_mul,abs_of_nonneg (Real.sqrt_nonneg (n:ℝ))]
  rw [events]
  have first := empirical_scaled_chebyshev t ρ ht hρ (fun k => summary k 0) (summary_memLp t ρ ht hρ 0) n hn K hK
  have second := empirical_scaled_chebyshev t ρ ht hρ (fun k => summary k 1) (summary_memLp t ρ ht hρ 1) n hn K hK
  rw [summary_integral t ρ ht hρ 0] at first
  rw [summary_integral t ρ ht hρ 1] at second
  exact (measureReal_union_le _ _).trans ((add_le_add first second).trans_eq (add_div _ _ _).symm)

lemma summary_chebyshev (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ)
    (n : ℕ) (hn : 0<n) (c : ℝ) (hc : 0<c) :
    (sampleLaw t ρ ht hρ n).real {w | c <
      ‖empiricalSummary w-momentMap (parameterCoordinates (t,ρ))‖}≤
      (variance (fun k => summary k 0) (observationLaw t ρ ht hρ)+
        variance (fun k => summary k 1) (observationLaw t ρ ht hρ))/(n:ℝ)/c^2 := by
  have npos : (0:ℝ)<n := Nat.cast_pos.mpr hn
  have sqpos := Real.sqrt_pos.mpr npos
  have events : {w : Fin n → ℕ | c < ‖empiricalSummary w-momentMap (parameterCoordinates (t,ρ))‖}=
      {w | c*Real.sqrt n < Real.sqrt n*‖empiricalSummary w-momentMap (parameterCoordinates (t,ρ))‖} := by
    ext w
    change (c < ‖empiricalSummary w-momentMap (parameterCoordinates (t,ρ))‖) ↔
      c*Real.sqrt n < Real.sqrt n*‖empiricalSummary w-momentMap (parameterCoordinates (t,ρ))‖
    rw [mul_comm c, mul_lt_mul_iff_right₀ sqpos]
  rw [events]
  have b := summary_scaled_chebyshev t ρ ht hρ n hn (c*Real.sqrt n) (mul_pos hc sqpos)
  calc
    _ ≤ _ := b
    _ = _ := by rw [mul_pow,Real.sq_sqrt npos.le]; ring

lemma summary_law_of_large_numbers (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ) (c : ℝ) (hc : 0<c) :
    Tendsto (fun n : ℕ => (sampleLaw t ρ ht hρ n).real
      {w | c < ‖empiricalSummary w-momentMap (parameterCoordinates (t,ρ))‖}) atTop (nhds 0) := by
  have invn : Tendsto (fun n : ℕ => ((n:ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  let V := variance (fun k => summary k 0) (observationLaw t ρ ht hρ)+
    variance (fun k => summary k 1) (observationLaw t ρ ht hρ)
  have boundlimit : Tendsto (fun n : ℕ => V/(n:ℝ)/c^2) atTop (nhds 0) := by
    simpa only [mul_zero,zero_mul,zero_div,div_eq_mul_inv] using (invn.const_mul V).div_const (c^2)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le ENNReal.toReal_nonneg
  · intro b hb
    filter_upwards [boundlimit.eventually (Iio_mem_nhds hb),eventually_ge_atTop 1] with n hn hnpos
    exact (summary_chebyshev t ρ ht hρ n (by omega) c hc).trans_lt hn

end YuleFit
