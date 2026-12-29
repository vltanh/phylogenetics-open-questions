module

public import InheritanceMoments.DesignDefs
public import InheritanceMoments.Flags
public import InheritanceMoments.Sites

@[expose] public section
namespace InheritanceMoments

noncomputable section

open MeasureTheory ProbabilityTheory

theorem pair_contrast {k : ℕ} {c : DNA} (hc : c ≠ neutral) (s : ℝ)
    (t : Fin k → ℝ) (x : Fin k → DNA) :
    pairContrast c s t x = Real.exp (-s * ∑ i, t i) := by
  have hc' : combine c c = neutral := by simp [combine, neutral]
  unfold pairContrast
  rw [← Fintype.prod_sum (fun i (z : DNA × DNA) =>
      (substitution (s/2*t i) (x i) z.1 * character c z.1) *
      (substitution (s/2*t i) (x i) z.2 * character c z.2)),
    Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum _ _
    (fun y => substitution (s/2*t i) (x i) y * character c y)
    (fun y => substitution (s/2*t i) (x i) y * character c y)]
  rw [substitution_eigen, mul_mul_mul_comm, character_product, hc', character_identity,
    mul_one, ← Real.exp_add]
  simp only [active, ite_eq_right hc]
  congr 1
  ring

theorem response_eq {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} (D : Arms Ω k)
    {c : DNA} (hc : c ≠ neutral) (s τ : ℝ) (σ : Flags k) :
    response D c s τ σ = Real.exp (-s * (k * τ)) * lagTransform D s σ := by
  unfold response lagTransform
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ω => by
    dsimp only
    rw [pair_contrast hc, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, Fintype.card_fin, mul_add, Real.exp_add]

theorem wait_event {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {D : Arms Ω k}
    {s T : ℝ} (h : Separated D s T) (hk : 0 < k) (hs : 0 < s) (hT : 0 < T) :
    (1 - Real.exp (-s*T))^k ≤ (D.law : Measure Ω).real
      {ω | ∀ i, D.wait ω i ≤ T / k} := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hr : ∀ i, 0 < D.rate i := fun i => (mul_pos hk' hs).trans_le (h.fast i)
  let : ∀ i, IsProbabilityMeasure (expMeasure (D.rate i)) :=
    fun i => isProbabilityMeasure_expMeasure (hr i)
  have he : {ω | ∀ i, D.wait ω i ≤ T / k} =
      D.wait ⁻¹' (Set.univ.pi (fun _ => Set.Iic (T / k))) := by
    ext
    simp
    rfl
  rw [he, Measure.real_def, h.independent.measure_preimage
      (MeasurableSet.univ_pi (fun _ => measurableSet_Iic)).nullMeasurableSet,
      Measure.pi_pi, ENNReal.toReal_prod]
  calc
    _ = ∏ _i : Fin k, (1 - Real.exp (-s*T)) := by simp
    _ ≤ _ := by
      apply Finset.prod_le_prod₀ (fun _ _ => sub_nonneg.mpr
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hT.le)))
      intro i _
      rw [← Measure.real_def, ← cdf_eq_real, cdf_expMeasure_eq (hr i), ite_eq_left (by positivity)]
      apply sub_le_sub_left
      rw [Real.exp_le_exp, neg_mul, neg_le_neg_iff, ← mul_div_assoc, le_div_iff₀ hk']
      nlinarith [mul_le_mul_of_nonneg_right (h.fast i) hT.le]

theorem lag_integrable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {D : Arms Ω k}
    {s T : ℝ} (h : Separated D s T) (hs : 0 < s) (σ : Flags k) :
    Integrable (fun ω => Real.exp (-s * ∑ i, D.lag σ ω i)) (D.law : Measure Ω) := by
  have hm := h.measurable σ
  apply (integrable_const (1 : ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
  apply Filter.Eventually.of_forall
  intro ω
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
    (Finset.sum_nonneg (fun i _ => h.nonneg σ ω i))

theorem lag_lower {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {D : Arms Ω k}
    {s T : ℝ} (h : Separated D s T) (hk : 0 < k) (hs : 0 < s) (hT : 0 < T) :
    (Real.exp (-s*T) * (1 - Real.exp (-s*T)))^k ≤ lagTransform D s (allLeft k) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  let E := {ω | ∀ i, D.wait ω i ≤ T / k}
  have hE : MeasurableSet E := by
    unfold E
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    exact measurableSet_le ((measurable_pi_apply i).comp h.independent.measurable)
      measurable_const
  let H := Real.exp (-s*T)^k
  calc
    _ = (1 - Real.exp (-s*T))^k * H := by rw [mul_pow, mul_comm]
    _ ≤ (D.law : Measure Ω).real E * H :=
      mul_le_mul_of_nonneg_right (wait_event h hk hs hT) (by unfold H; positivity)
    _ = ∫ ω, E.indicator (fun _ => H) ω ∂(D.law : Measure Ω) := by
      rw [integral_indicator_const _ hE, smul_eq_mul]
    _ ≤ _ := by
      apply integral_mono ((integrable_const H).indicator hE) (lag_integrable h hs _)
      intro ω
      by_cases hω : ω ∈ E
      · rw [Set.indicator_of_mem hω]
        have hw : ∑ i, D.wait ω i ≤ T := by
          calc
            _ ≤ ∑ _i : Fin k, T/k := Finset.sum_le_sum (fun i _ => hω i)
            _ = _ := by simp; field_simp
        have hz : ∑ i, D.lag (allLeft k) ω i ≤ k*T := by
          simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h.early ω hw i)
        unfold H
        rw [← Real.exp_natCast_mul, Real.exp_le_exp]
        nlinarith [mul_le_mul_of_nonneg_left hz hs.le]
      · rw [Set.indicator_of_notMem hω]
        exact (Real.exp_pos _).le

theorem lag_upper {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {D : Arms Ω k}
    {s T : ℝ} (h : Separated D s T) (hs : 0 < s) (σ : Flags k) (hn : σ ≠ allLeft k) :
    |lagTransform D s σ| ≤ Real.exp (-s*T)^(3*k) := by
  unfold lagTransform
  rw [abs_of_nonneg (integral_nonneg (fun _ => (Real.exp_pos _).le))]
  calc
    _ ≤ ∫ _ : Ω, Real.exp (-s*T)^(3*k) ∂(D.law : Measure Ω) := by
      apply integral_mono (lag_integrable h hs _) (integrable_const _)
      intro ω
      obtain ⟨j,hj⟩ := h.off σ hn ω
      have hz := hj.trans (Finset.single_le_sum (s := Finset.univ)
        (fun i _ => h.nonneg σ ω i) (Finset.mem_univ j))
      rw [← Real.exp_natCast_mul, Real.exp_le_exp]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hz hs.le]
    _ = _ := by simp

theorem contrast_positive {k : ℕ} {K : Flags k → ℝ} {u : ℝ} (hk : 0 < k)
    (h0 : 0 < u) (h1 : u < 1/2) (hl : (u*(1-u))^k ≤ K (allLeft k))
    (hu : ∀ σ, σ ≠ allLeft k → |K σ| ≤ u^(3*k)) :
    0 < contrast K := by
  let R := Finset.univ.erase (allLeft k)
  let f := fun σ => K σ * (-1 : ℝ)^rightFlags σ
  have hab : |∑ σ ∈ R, f σ| ≤ (2*u^3)^k := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have hf : ∀ σ ∈ R, |f σ| ≤ u^(3*k) := by
      intro σ hσ
      simpa [f,abs_mul] using hu σ (Finset.mem_erase.mp hσ).1
    apply (Finset.sum_le_card_nsmul _ _ _ hf).trans
    rw [nsmul_eq_mul, mul_pow, ← pow_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hc : R.card ≤ 2^k := by
      simpa [Flags,Fintype.card_fun] using Finset.card_le_univ R
    exact_mod_cast hc
  have hgap : 2 * u^3 < u * (1-u) := by
    have ht : 2 * u^2 < 1-u := by nlinarith
    nlinarith [mul_lt_mul_of_pos_left ht h0]
  have hlt := (hab.trans_lt (pow_lt_pow_left₀ hgap (by positivity) hk.ne')).trans_le hl
  have hleft : f (allLeft k) = K (allLeft k) := by simp [f,rightFlags,allLeft]
  change 0 < ∑ σ, f σ
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (allLeft k)), hleft]
  change 0 < ∑ σ ∈ R, f σ + _
  linarith [neg_le_abs (∑ σ ∈ R, f σ)]

theorem response_positive {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {D : Arms Ω k}
    {c : DNA} {s T : ℝ} (h : Separated D s T) (hc : c ≠ neutral) (hk : 0 < k)
    (hs : 0 < s) (hT : 0 < T) (hu : 1 < s*T) (τ : ℝ) :
    0 < contrast (response D c s τ) := by
  have h1 : Real.exp (-s*T) < 1/2 := by
    rw [neg_mul, Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (s*T)]
  have hres : 0 < contrast (lagTransform D s) :=
    contrast_positive hk (Real.exp_pos _) h1 (lag_lower h hk hs hT) (lag_upper h hs)
  unfold contrast at *
  simp_rw [response_eq D hc, mul_assoc, ← Finset.mul_sum]
  exact mul_pos (Real.exp_pos _) hres

theorem mixed_top {μ ν : Law} {k : ℕ} (h : ∀ i, i < k → moment μ i = moment ν i)
    (a b : ℕ) (hab : a + b = k) :
    mixedMoment μ a b - mixedMoment ν a b =
      (-1 : ℝ)^b * (moment μ k - moment ν k) := by
  induction b generalizing a with
  | zero => simp [← hab]
  | succ b ih =>
    have hlow : SameMoments μ ν (a+b) := fun i hi => h i (by omega)
    have h0 := mixedMoment_eq_of_sameMoments hlow a b (le_refl _)
    have h1 := ih (a+1) (by omega)
    rw [pow_succ]
    linarith [mixedMoment_step μ a b, mixedMoment_step ν a b]

theorem routing_top {μ ν : Law} {k : ℕ} (h : ∀ i, i < k → moment μ i = moment ν i)
    (K : Flags k → ℝ) :
    routingAverage μ leftFlags rightFlags K - routingAverage ν leftFlags rightFlags K =
      contrast K * (moment μ k - moment ν k) := by
  rw [routingAverage_eq, routingAverage_eq, ← Finset.sum_sub_distrib, contrast, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  rw [← mul_sub, mixed_top h _ _ (flag_size σ), mul_assoc]

theorem score_top {μ ν : Law} {k : ℕ} (h : ∀ i, i < k → moment μ i = moment ν i)
    (C : ∀ j, Flags j → ℝ) (w : ℝ) (K : Flags k → ℝ) :
    score μ k C w K - score ν k C w K =
      w * (contrast K * (moment μ k - moment ν k)) := by
  unfold score
  rw [← routing_top h K, mul_sub]
  have he : ∀ j ∈ Finset.range k,
      routingAverage μ leftFlags rightFlags (C j) = routingAverage ν leftFlags rightFlags (C j) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hm : SameMoments μ ν j := fun i hi => h i (hi.trans_lt hj')
    exact routingAverage_eq_of_sameMoments hm _ _ _ fun σ => (flag_size σ).le
  rw [Finset.sum_congr rfl he, add_sub_add_left_eq_sub]

theorem design_iff {Ω : Type*} [MeasurableSpace Ω] (μ ν : Law) (n : ℕ)
    (D : ∀ k, Arms Ω k) (C : ℕ → ∀ j, Flags j → ℝ) (w : ℕ → ℝ)
    {c : DNA} {s T : ℝ} (hc : c ≠ neutral) (hs : 0 < s) (hT : 0 < T) (hu : 1 < s*T)
    (h : ∀ k, 0 < k → k ≤ n → Separated (D k) s T)
    (hw : ∀ k, 0 < k → k ≤ n → 0 < w k) (τ : ℝ) :
    (∀ k, 0 < k → k ≤ n →
      score μ k (C k) (w k) (response (D k) c s τ) =
      score ν k (C k) (w k) (response (D k) c s τ)) ↔ SameMoments μ ν n := by
  constructor
  · intro he k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hkn
      by_cases hk : 0 < k
      · have hlow : ∀ i, i < k → moment μ i = moment ν i := fun i hi =>
          ih i hi (by omega)
        have hd := score_top hlow (C k) (w k) (response (D k) c s τ)
        rw [he k hk hkn, sub_self, eq_comm, mul_eq_zero, mul_eq_zero] at hd
        have hp := response_positive (h k hk hkn) hc hk hs hT hu τ
        exact sub_eq_zero.mp ((hd.resolve_left (hw k hk hkn).ne').resolve_left hp.ne')
      · have hk' : k = 0 := by omega
        simp [hk']
  · intro hm k _ hkn
    have hlow : ∀ i, i < k → moment μ i = moment ν i := fun i hi => hm i (by omega)
    apply sub_eq_zero.mp
    rw [score_top hlow, hm k hkn, sub_self, mul_zero, mul_zero]

end

end InheritanceMoments
