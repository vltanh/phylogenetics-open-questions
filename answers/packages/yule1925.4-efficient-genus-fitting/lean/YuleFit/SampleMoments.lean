module
public import YuleFit.ScoreLawMoments
@[expose] public noncomputable section
namespace YuleFit
open scoped BigOperators Topology
open MeasureTheory ProbabilityTheory

lemma linear_growth_memLp (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ)
    (g : ℕ → ℝ) (hg : LinearGrowth g) : MemLp g 2 (genusPMF a θ ha hb hθ).toMeasure := by
  apply (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).mpr
  simpa only [pow_two] using genus_integrable_product a θ ha hb hθ g g hg hg

lemma empirical_memLp (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ) (g : ℕ → ℝ)
    (hg : MemLp g 2 (observationLaw t ρ ht hρ)) (n : ℕ) :
    MemLp (fun w : Fin n → ℕ => emp w g) 2 (sampleLaw t ρ ht hρ n) := by
  have hi (i : Fin n) : MemLp (fun w : Fin n → ℕ => g (w i)) 2
      (sampleLaw t ρ ht hρ n) := by
    rw [sample_observation_product]
    exact hg.comp_measurePreserving (measurePreserving_eval _ i)
  have hs := memLp_finsetSum Finset.univ (fun i _ => hi i)
  have normalized := hs.mul_const ((n:ℝ)⁻¹)
  simpa only [emp,div_eq_mul_inv] using normalized

lemma empirical_expectation (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ) (g : ℕ → ℝ)
    (hg : MemLp g 2 (observationLaw t ρ ht hρ)) (n : ℕ) (hn : 0<n) :
    (∫ w : Fin n → ℕ,emp w g ∂sampleLaw t ρ ht hρ n)=∫ k,g k ∂observationLaw t ρ ht hρ := by
  have hi (i : Fin n) : Integrable (fun w : Fin n → ℕ => g (w i))
      (sampleLaw t ρ ht hρ n) := by
    rw [sample_observation_product]
    exact ((hg.comp_measurePreserving (measurePreserving_eval _ i))).integrable (by norm_num)
  unfold emp
  rw [integral_div,show (fun w : Fin n → ℕ => ∑ i,g (w i))=
      (fun w : Fin n → ℕ => ∑ i ∈ Finset.univ,g (w i)) by simp,
    integral_finsetSum Finset.univ (fun i _ => hi i)]
  have eval (i : Fin n) : (∫ w : Fin n → ℕ,g (w i) ∂sampleLaw t ρ ht hρ n)=
      ∫ k,g k ∂observationLaw t ρ ht hρ := by
    rw [sample_observation_product]
    exact integral_comp_eval hg.aestronglyMeasurable
  simp_rw [eval]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp [ne_of_gt (Nat.cast_pos.mpr hn : (0:ℝ)<n)]

lemma empirical_variance (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ) (g : ℕ → ℝ)
    (hg : MemLp g 2 (observationLaw t ρ ht hρ)) (n : ℕ) :
    variance (fun w : Fin n → ℕ => emp w g) (sampleLaw t ρ ht hρ n)=
      variance g (observationLaw t ρ ht hρ)/(n:ℝ) := by
  have factor (w : Fin n → ℕ) : emp w g=(∑ i,g (w i))*((n:ℝ)⁻¹) := by rw [emp,div_eq_mul_inv]
  simp_rw [factor]
  rw [variance_mul_const,sample_observation_product]
  have sumVariance := variance_sum_pi (μ := fun _ : Fin n => observationLaw t ρ ht hρ)
    (X := fun _ : Fin n => g) (fun _ => hg)
  have equal : (fun w : Fin n → ℕ => ∑ i,g (w i))=(∑ i : Fin n,fun w : Fin n → ℕ => g (w i)) := by
    funext w
    simp
  rw [equal,sumVariance]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  by_cases zero : n=0
  · simp [zero]
  · field_simp [Nat.cast_ne_zero.mpr zero]

lemma empirical_chebyshev (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ) (g : ℕ → ℝ)
    (hg : MemLp g 2 (observationLaw t ρ ht hρ)) (n : ℕ) (hn : 0<n) (c : ℝ) (hc : 0<c) :
    (sampleLaw t ρ ht hρ n).real {w | c < |emp w g-(∫ k,g k ∂observationLaw t ρ ht hρ)|}≤
      variance g (observationLaw t ρ ht hρ)/(n:ℝ)/c^2 := by
  have chebyshev := meas_ge_le_variance_div_sq (empirical_memLp t ρ ht hρ g hg n) hc
  rw [empirical_expectation t ρ ht hρ g hg n hn,empirical_variance t ρ ht hρ g hg n] at chebyshev
  have bounded := (measure_mono (show {w : Fin n → ℕ | c < |emp w g-(∫ k,g k ∂observationLaw t ρ ht hρ)|} ⊆
      {w | c≤|emp w g-(∫ k,g k ∂observationLaw t ρ ht hρ)|} from fun w hw => by
        change c < |emp w g-(∫ k,g k ∂observationLaw t ρ ht hρ)| at hw
        change c≤|emp w g-(∫ k,g k ∂observationLaw t ρ ht hρ)|
        exact hw.le)).trans chebyshev
  have realBound := ENNReal.toReal_mono ENNReal.ofReal_ne_top bounded
  rw [ENNReal.toReal_ofReal (by exact div_nonneg (div_nonneg (variance_nonneg g _) (Nat.cast_nonneg (α := ℝ) n)) (sq_nonneg c) : 0≤variance g (observationLaw t ρ ht hρ)/(n:ℝ)/c^2)] at realBound
  exact realBound

lemma empirical_law_of_large_numbers (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ) (g : ℕ → ℝ)
    (hg : MemLp g 2 (observationLaw t ρ ht hρ)) (c : ℝ) (hc : 0<c) :
    Filter.Tendsto (fun n : ℕ => (sampleLaw t ρ ht hρ n).real
      {w | c < |emp w g-(∫ k,g k ∂observationLaw t ρ ht hρ)|}) Filter.atTop (nhds 0) := by
  have invn : Filter.Tendsto (fun n : ℕ => ((n:ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have boundlimit : Filter.Tendsto (fun n : ℕ => variance g (observationLaw t ρ ht hρ)/(n:ℝ)/c^2)
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero,zero_mul,zero_div,div_eq_mul_inv] using
      (invn.const_mul (variance g (observationLaw t ρ ht hρ))).div_const (c^2)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Filter.Eventually.of_forall fun n => ha.trans_le ENNReal.toReal_nonneg
  · intro b hb
    filter_upwards [boundlimit.eventually (Iio_mem_nhds hb),Filter.eventually_ge_atTop 1] with n hn hnpos
    exact (empirical_chebyshev t ρ ht hρ g hg n (by omega) c hc).trans_lt hn

lemma empirical_scaled_chebyshev (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ) (g : ℕ → ℝ)
    (hg : MemLp g 2 (observationLaw t ρ ht hρ)) (n : ℕ) (hn : 0<n) (K : ℝ) (hK : 0<K) :
    (sampleLaw t ρ ht hρ n).real
      {w | K < |Real.sqrt n*(emp w g-(∫ k,g k ∂observationLaw t ρ ht hρ))|}≤
      variance g (observationLaw t ρ ht hρ)/K^2 := by
  have npos : (0:ℝ)<n := Nat.cast_pos.mpr hn
  have sqpos : 0<Real.sqrt n := Real.sqrt_pos.mpr npos
  have events : {w : Fin n → ℕ | K < |Real.sqrt n*(emp w g-(∫ k,g k ∂observationLaw t ρ ht hρ))|}=
      {w | K/Real.sqrt n < |emp w g-(∫ k,g k ∂observationLaw t ρ ht hρ)|} := by
    ext w
    change (K < |Real.sqrt n*(emp w g-(∫ k,g k ∂observationLaw t ρ ht hρ))|) ↔ _
    rw [abs_mul,abs_of_pos sqpos,mul_comm (Real.sqrt n)]
    exact (div_lt_iff₀ sqpos).symm
  rw [events]
  have bound := empirical_chebyshev t ρ ht hρ g hg n hn (K/Real.sqrt n) (div_pos hK sqpos)
  calc
    _ ≤ variance g (observationLaw t ρ ht hρ)/(n:ℝ)/(K/Real.sqrt n)^2 := bound
    _ = _ := by
      rw [div_pow,Real.sq_sqrt npos.le]
      field_simp [hK.ne',npos.ne']

end YuleFit
