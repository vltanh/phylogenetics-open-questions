module

public import SpectralRecovery.Observation
public import SpectralRecovery.SequenceLaplace
public import SpectralRecovery.SequenceObservation

set_option autoImplicit false

@[expose] public section

namespace SpectralRecovery
noncomputable section
open scoped Classical

open MeasureTheory Set Filter Topology Sequence

theorem life_measurable (e : ExpEdge) : MeasurableSet e.life := by
  cases h : e.death with
  | none => simpa [ExpEdge.life, ExpEdge.Active, h, Ioi] using
      (measurableSet_Ioi (a := e.birth))
  | some d => simpa [ExpEdge.life, ExpEdge.Active, h, Ioo] using
      (measurableSet_Ioo (a := e.birth) (b := d))

theorem edge_exponential_integrable (e : ExpEdge) {r : ℝ} (hr : 0 < r) :
    Integrable (e.life.indicator (fun t => Real.exp (-r*t))) := by
  apply (integrable_indicator_iff (life_measurable e)).mpr
  exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) e.birth).mono_set (fun _ h => h.1)

theorem edge_exponential_integral (e : ExpEdge) (he : e.Valid) {r : ℝ} (hr : 0 < r) :
    (∫ t, e.life.indicator (fun u => Real.exp (-r*u)) t) =
      (Real.exp (-r*e.birth) - e.death.elim 0 (fun d => Real.exp (-r*d))) / r := by
  rw [integral_indicator (life_measurable e)]
  cases hd : e.death with
  | none =>
      have h : e.life = Ioi e.birth := by ext; simp [ExpEdge.life, ExpEdge.Active, hd]
      rw [h, integral_exp_mul_Ioi (neg_lt_zero.mpr hr)]
      simp
  | some d =>
      have h : e.life = Ioo e.birth d := by ext; simp [ExpEdge.life, ExpEdge.Active, hd]
      have hle := (he.2.2 d hd).le
      rw [h, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hle,
        ← intervalIntegral.integral_Ioi_sub_Ioi
          (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) e.birth) hle,
        integral_exp_mul_Ioi (neg_lt_zero.mpr hr), integral_exp_mul_Ioi (neg_lt_zero.mpr hr)]
      simp [sub_div]

theorem edge_contrast_factor (e : ExpEdge) (ν : ℝ) (k : ℕ) :
    (fun t => e.coeff t * Real.exp (-e.rate*t) * Real.exp (-ν*t)^k) =
    (fun t => e.amplitude * e.life.indicator
      (fun u => Real.exp (-(e.rate + ν*(k:ℝ))*u)) t) := by
  funext t
  simp_rw [endpoint_exponential_identity]
  by_cases h : e.Active t <;> simp [ExpEdge.life, ExpEdge.coeff, h, Set.indicator, mul_assoc]

theorem edge_power_integrable (e : ExpEdge) (he : e.Valid)
    {ν : ℝ} (hν : 0 < ν) (k : ℕ) :
    Integrable (fun t => e.coeff t * Real.exp (-e.rate*t) * Real.exp (-ν*t)^k) := by
  rw [edge_contrast_factor]
  exact (edge_exponential_integrable e
    (add_pos_of_pos_of_nonneg he.1 (mul_nonneg hν.le (Nat.cast_nonneg k)))).const_mul _

/-- `lem:integral` Integrating the density against the clock contrast on each open lifetime yields the endpoint sample, including the infinite stem. -/
theorem edge_power_integral (e : ExpEdge) (he : e.Valid)
    {ν : ℝ} (hν : 0 < ν) (k : ℕ) :
    (∫ t, e.coeff t * Real.exp (-e.rate*t) * Real.exp (-ν*t)^k) =
    (pieceFromEdge ν e).sample k := by
  rw [edge_contrast_factor, integral_const_mul, edge_exponential_integral e he
      (add_pos_of_pos_of_nonneg he.1 (mul_nonneg hν.le (Nat.cast_nonneg k))),
    edge_sample_integral_formula ν e hν he.1]
  unfold edgeLaplaceIntegralFormula
  ring

variable {ι : Type*} [Fintype ι]

theorem sampleSum_map (ps : List LaplacePiece) (k : ℕ) :
    sampleSum ps k = (ps.map (fun p => p.sample k)).sum := by
  induction ps with
  | nil => rfl
  | cons x xs ih => simp only [sampleSum, List.map_cons, List.sum_cons, ih]

/-- `lem:integral` The population power moment equals the sum of the literal Laplace fractions of its edges. -/
theorem profile_power_integral (E : ι → ExpEdge) (he : ∀ i, (E i).Valid)
    {ν : ℝ} (hν : 0 < ν) (k : ℕ) :
    (∫ t, profileDensity E t * Real.exp (-ν*t)^k) = profileSamples ν (flatten E) k := by
  simp only [profileDensity, Finset.sum_mul, profileSamples, flatten,
    sampleSum_map, List.map_map, Function.comp_def]
  rw [integral_finsetSum _ (fun i _ => edge_power_integrable (E i) (he i) hν k)]
  simp_rw [edge_power_integral _ (he _) hν k]
  rw [← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset]

theorem profile_integrable (E : ι → ExpEdge) (he : ∀ i, (E i).Valid) :
    Integrable (profileDensity E) := by
  apply integrable_finsetSum
  intro i _
  simpa using edge_power_integrable (E i) (he i) (show (0:ℝ) < 1 by norm_num) 0

theorem profile_zero_neg (E : ι → ExpEdge) (he : ∀ i, 0 ≤ (E i).birth)
    {t : ℝ} (ht : t < 0) : profileDensity E t = 0 := by
  have hw (i : ι) : ¬(E i).Active t := fun h => (ht.trans_le (he i)).not_ge h.1.le
  simp [profileDensity, ExpEdge.coeff, hw]

theorem profile_continuous (E : ι → ExpEdge) {t : ℝ} (ht : t ∉ profileEndpoints E) :
    ContinuousAt (profileDensity E) t := by
  obtain ⟨a,b,ha,hb,hgap⟩ := finite_endpoint_gap _ _ ht
  let F := fun s : ℝ => ∑ i, (E i).coeff t * Real.exp (-(E i).rate*s)
  have hc : Continuous F := by unfold F; fun_prop
  apply hc.continuousAt.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ha hb] with s hs
  apply Finset.sum_congr rfl
  intro i _
  have h := active_constant_on_gap (E i) hs ⟨ha,hb⟩
    (hgap _ (birth_mem_profileEndpoints E i))
    (fun d hd => hgap d (death_mem_profileEndpoints E i d hd))
  simp [ExpEdge.coeff, h]

end
end SpectralRecovery
