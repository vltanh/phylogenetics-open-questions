module

public import HybridCutoff.Sample

@[expose] public noncomputable section

open HybridCutoff Finset MeasureTheory ProbabilityTheory Filter
open scoped Classical Topology

namespace HybridCutoffProof

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T R : Ω → ℝ} {m : ℝ}

lemma unique_endpoint {a b : ℝ} (ha : LowerEndpoint μ T a) (hb : LowerEndpoint μ T b) :
    a = b := by
  rcases lt_trichotomy a b with h|h|h
  · obtain ⟨c,hc,hc'⟩ := exists_between h
    exact ((ha.2 c hc).ne' (hb.1 c hc')).elim
  · exact h
  obtain ⟨c,hc,hc'⟩ := exists_between h
  exact ((hb.2 c hc).ne' (ha.1 c hc')).elim

lemma lower_map (hT : Measurable T) (hlo : ∀ᵐ ω ∂μ, m ≤ T ω)
    (hhi : ∀ b > m, 0 < μ {ω | T ω ≤ b}) : LowerEndpoint (μ.map T) id m := by
  constructor
  · intro a ha
    change μ.map T (Set.Iic a) = 0
    rw [Measure.map_apply hT measurableSet_Iic]
    apply nonpos_iff_eq_zero.mp
    have hs : T ⁻¹' Set.Iic a ≤ᵐ[μ] (∅ : Set Ω) := by
      filter_upwards [hlo] with ω hω
      exact fun hx => (ha.not_ge (hω.trans hx)).elim
    simpa using measure_mono_ae hs
  intro b hb
  change 0 < μ.map T (Set.Iic b)
  rw [Measure.map_apply hT measurableSet_Iic]
  exact hhi b hb

lemma log_endpoint (hT : Measurable T) (hm : 0 < m) (h : LowerEndpoint μ T m) :
    LowerEndpoint (μ.map (Real.log ∘ T)) id (Real.log m) := by
  refine lower_map hT.log ?_ ?_
  · exact (endpoint_ae h).mono fun _ hω => Real.log_le_log hm hω
  intro b hb
  have hs : {ω | T ω ≤ Real.exp b} ≤ᵐ[μ] {ω | Real.log (T ω) ≤ b} := by
    filter_upwards [endpoint_ae h] with ω hω
    intro hx
    exact (Real.log_le_log (hm.trans_le hω) hx).trans_eq (Real.log_exp _)
  exact (h.2 _ ((Real.log_lt_iff_lt_exp hm).mp hb)).trans_le (measure_mono_ae hs)

lemma sum_endpoint {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {p q : ℝ} (hp : LowerEndpoint P id p) (hq : LowerEndpoint Q id q) :
    LowerEndpoint ((P.prod Q).map (fun z => z.1 + z.2)) id (p+q) := by
  apply lower_map (measurable_fst.add measurable_snd)
  · filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (endpoint_ae hp),
      measurePreserving_snd.quasiMeasurePreserving.ae (endpoint_ae hq)] with z hz hz'
    exact add_le_add hz hz'
  intro b hb
  let δ := (b - (p+q)) / 2
  have hd : 0 < δ := by unfold δ; linarith
  refine lt_of_lt_of_le ?_ (measure_mono (s := Set.Iic (p+δ) ×ˢ Set.Iic (q+δ)) ?_)
  · rw [Measure.prod_prod]
    exact ENNReal.mul_pos (hp.2 (p+δ) (by linarith)).ne' (hq.2 (q+δ) (by linarith)).ne'
  intro z hz
  exact (add_le_add hz.1 hz.2).trans_eq (by unfold δ; ring)

lemma finite_mean (hT : Measurable T) (hm : 0 < m)
    (h : LowerEndpoint μ T m) (hi : HasExpMoment μ T) : Integrable T μ := by
  obtain ⟨c,hc,hint⟩ := hi
  refine (hint.div_const c).mono' hT.aestronglyMeasurable ?_
  filter_upwards [endpoint_ae h] with ω hω
  rw [Real.norm_eq_abs,abs_of_pos (hm.trans_le hω),le_div_iff₀ hc,mul_comm]
  exact le_trans (by linarith) (Real.add_one_le_exp _)

lemma analytic_log [IsProbabilityMeasure μ] (hT : Measurable T) (hm : 0 < m)
    (h : LowerEndpoint μ T m) (hi : Integrable T μ) :
    AnalyticOnNhd ℂ (complexMGF (Real.log ∘ T) μ) {z : ℂ | z.re ∈ Set.Ioo (-1 : ℝ) 1} := by
  have hlo : -1 ∈ integrableExpSet (Real.log ∘ T) μ := by
    refine (integrable_const (μ := μ) (m⁻¹)).mono' ((measurable_const.mul hT.log).exp.aestronglyMeasurable) ?_
    filter_upwards [endpoint_ae h] with ω hω
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),neg_one_mul,Real.exp_neg,
      Function.comp_apply,Real.exp_log (hm.trans_le hω)]
    simpa only [one_div] using one_div_le_one_div_of_le hm hω
  have hhi : 1 ∈ integrableExpSet (Real.log ∘ T) μ := by
    refine hi.congr ?_
    filter_upwards [endpoint_ae h] with ω hω
    simp [Real.exp_log (hm.trans_le hω)]
  intro z hz
  refine analyticAt_complexMGF (mem_interior_iff_mem_nhds.mpr ?_)
  exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds hz)
    (Set.Ioo_subset_Icc_self.trans (convex_integrableExpSet.ordConnected.out hlo hhi))

lemma observed_cf [IsProbabilityMeasure μ] (hT : Measurable T) (hR : Measurable R)
    (hpT : ∀ᵐ ω ∂μ, 0 < T ω) (hpR : ∀ᵐ ω ∂μ, 0 < R ω)
    (hi : IndepFun R T μ) (t : ℝ) :
    observedLogCF μ R T t =
      charFun (μ.map (Real.log ∘ R)) t * complexMGF (Real.log ∘ T) μ (t * Complex.I) := by
  have hh := hi.comp Real.measurable_log Real.measurable_log
  have he : (fun ω => Real.log (R ω * T ω)) =ᵐ[μ]
      (fun ω => (Real.log ∘ R) ω + (Real.log ∘ T) ω) := by
    filter_upwards [hpT,hpR] with ω ht hr using Real.log_mul hr.ne' ht.ne'
  change complexMGF (fun ω => Real.log (R ω * T ω)) μ _ = _
  have hm : Measurable (fun ω => Real.log (R ω * T ω)) := (hR.mul hT).log
  have hr : Measurable (Real.log ∘ R) := hR.log
  have ht : Measurable (Real.log ∘ T) := hT.log
  rw [complexMGF_mul_I hm.aemeasurable,Measure.map_congr he,
    hh.charFun_map_fun_add_eq_mul hr.aemeasurable ht.aemeasurable,
    complexMGF_mul_I ht.aemeasurable]
  rfl

lemma continue_cross {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f {z : ℂ | z.re ∈ Set.Ioo (-1 : ℝ) 1})
    (hg : AnalyticOnNhd ℂ g {z : ℂ | z.re ∈ Set.Ioo (-1 : ℝ) 1})
    (h : ∀ᶠ t : ℝ in 𝓝 0, f (t * Complex.I) = g (t * Complex.I)) (t : ℝ) :
    f (t * Complex.I) = g (t * Complex.I) := by
  have ht : Tendsto (fun s : ℝ => (s : ℂ) * Complex.I) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using (Complex.continuous_ofReal.continuousAt.tendsto
        (x := 0)).mul_const Complex.I |>.mono_left
          (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    filter_upwards [self_mem_nhdsWithin] with x hx
    simpa [Complex.I_ne_zero] using hx
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hf hg
    ((convex_Ioo (𝕜 := ℝ) (-1 : ℝ) 1).linear_preimage Complex.reLm).isPreconnected
    (z₀ := 0) (by simp) ?_ (by simp)
  exact ht.frequently ((h.filter_mono nhdsWithin_le_nhds).frequently)

lemma endpoint_from_product {P Q P' Q' : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure P']
    [IsProbabilityMeasure Q'] {a b a' b' : ℝ}
    (hp : LowerEndpoint P id a) (hq : LowerEndpoint Q id b)
    (hp' : LowerEndpoint P' id a') (hq' : LowerEndpoint Q' id b')
    (hc : ∀ t, charFun P t * charFun Q' t = charFun P' t * charFun Q t) :
    a + b' = a' + b := by
  have he : (P.prod Q').map (fun z => z.1 + z.2) = (P'.prod Q).map (fun z => z.1 + z.2) := by
    apply Measure.ext_of_charFun
    rw [charFun_map_add_prod_eq_mul,charFun_map_add_prod_eq_mul]
    exact funext hc
  have hsum := sum_endpoint hp hq'
  rw [he] at hsum
  exact unique_endpoint hsum (sum_endpoint hp' hq)

end HybridCutoffProof
