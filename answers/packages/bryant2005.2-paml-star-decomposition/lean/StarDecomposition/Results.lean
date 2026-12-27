import StarDecomposition.Defs

open scoped BigOperators Topology
open Filter MeasureTheory ProbabilityTheory

namespace StarDecomposition

theorem kernel_path (f g : ℝ) (a c : State) :
    (∑ b : State, kernel f a b * kernel g b c) = kernel (f * g) a c := by
  fin_cases a <;> fin_cases c <;>
    norm_num [Fin.sum_univ_four, kernel] <;> ring

theorem false_split_and_positive_lengths (t : ℝ) (ht : 0 < t) :
    interiorPendants witnessPendant ∧
    Real.exp (-t) ∈ Set.Ioo (0 : ℝ) 1 ∧ Real.exp (-5 * t) ∈ Set.Ioo (0 : ℝ) 1 ∧
    ¬containsSplit trueSplits wrongCherry := by
  refine ⟨?_, ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩,
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩, by unfold containsSplit; decide⟩
  intro i
  fin_cases i <;> norm_num [witnessPendant, Set.mem_Ioo]

private theorem kernel_row_sum (f : ℝ) (a : State) :
    (∑ b : State, kernel f a b) = 1 := by
  fin_cases a <;> norm_num [kernel, Fin.sum_univ_four] <;> ring

private theorem kernel_positive {f : ℝ} (hf : 0 < f ∧ f < 1) (a b : State) :
    0 < kernel f a b := by
  unfold kernel
  split_ifs <;> linarith [hf.1, hf.2]

theorem witness_positiveLaw (t : ℝ) (ht : 0 < t) : positiveLaw (witness t) := by
  classical
  obtain ⟨ha, hshort, hcentral, _⟩ := false_split_and_positive_lengths t ht
  constructor
  · intro x
    apply div_pos _ (by norm_num)
    apply Finset.sum_pos <;> [intro a _; exact Finset.univ_nonempty]
    apply Finset.sum_pos <;> [intro b _; exact Finset.univ_nonempty]
    apply Finset.sum_pos <;> [intro c _; exact Finset.univ_nonempty]
    apply Finset.sum_pos <;> [intro d _; exact Finset.univ_nonempty]
    exact mul_pos (mul_pos (mul_pos (kernel_positive hshort a c)
      (kernel_positive hcentral a b)) (kernel_positive hshort b d))
      (Finset.prod_pos fun i _ => kernel_positive (ha i) _ _)
  · have hEmission (a b c d : State) :
        (∑ x : Pattern, ∏ i : Taxon,
          kernel (witnessPendant i) (witnessParent a b c d i) (x i)) = 1 := by
      have hh := Finset.sum_prod_piFinset (Finset.univ : Finset State)
        (fun i : Taxon => kernel (witnessPendant i) (witnessParent a b c d i))
      simpa only [Fintype.piFinset_univ, kernel_row_sum, Finset.prod_const_one] using hh
    dsimp only [witness]
    rw [← Finset.sum_div, Finset.sum_comm]
    simp_rw [Finset.sum_comm (γ := Pattern), ← Finset.mul_sum, hEmission, mul_one]
    simp_rw [← Finset.mul_sum, kernel_row_sum, mul_one]
    simp_rw [mul_comm (kernel (Real.exp (-t)) _ _), ← Finset.mul_sum, kernel_row_sum, mul_one]
    simp only [kernel_row_sum]
    norm_num [Fin.sum_univ_four]

private theorem eventual_small (c : ℝ) (hc : 0 < c) :
    ∀ᶠ t : ℝ in 𝓝[Set.Ioi 0] 0, 0 < t ∧ t < c := by
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hc)] with t ht ht'
  exact ⟨ht, ht'⟩

theorem eventual_firstStep_of_profile (curve : ℝ → Law) (S : Split) (g : Split → ℝ)
    (hS : S.card = 2) (hpos : 0 < g S)
    (hstrict : ∀ T, T.card = 2 → T ≠ S → g T < g S)
    (hprofile : ∀ T, T.card = 2 →
      ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ t, 0 < t → t < δ →
        |score (splitModel T) (curve t) - score starModel (curve t) -
          t ^ 2 * g T / 2| ≤ C * t ^ 3) :
    ∀ᶠ t : ℝ in 𝓝[Set.Ioi 0] 0, firstStep (curve t) S := by
  obtain ⟨C, δ, hC, hδ, hb⟩ := hprofile S hS
  have best : ∀ᶠ t : ℝ in 𝓝[Set.Ioi 0] 0, score starModel (curve t) <
      score (splitModel S) (curve t) := by
    filter_upwards [eventual_small δ hδ,
      eventual_small (g S / (2 * C)) (div_pos hpos (by positivity))] with t ht hs
    have hcube := (abs_le.mp (hb t ht.1 ht.2)).1
    have hprod := mul_pos (sq_pos_of_pos ht.1)
      (sub_pos.mpr ((lt_div_iff₀ (by positivity : 0 < 2 * C)).mp hs.2))
    nlinarith
  have other (T : Split) : ∀ᶠ t : ℝ in 𝓝[Set.Ioi 0] 0, T.card = 2 → T ≠ S →
      score (splitModel T) (curve t) < score (splitModel S) (curve t) := by
    by_cases hT : T.card = 2 ∧ T ≠ S
    · obtain ⟨D, κ, hD, hκ, hd⟩ := hprofile T hT.1
      have hdiff : 0 < g S - g T := sub_pos.mpr (hstrict T hT.1 hT.2)
      have hdenom : 0 < 2 * (C + D) := by positivity
      filter_upwards [eventual_small δ hδ, eventual_small κ hκ,
        eventual_small ((g S - g T) / (2 * (C + D))) (div_pos hdiff hdenom)] with t ht ht' hs
      intro _ _
      have hfirst := (abs_le.mp (hb t ht.1 ht.2)).1
      have hsecond := (abs_le.mp (hd t ht.1 ht'.2)).2
      have hprod := mul_pos (sq_pos_of_pos ht.1)
        (sub_pos.mpr ((lt_div_iff₀ hdenom).mp hs.2))
      nlinarith
    · exact Eventually.of_forall fun _ hc hneq => (hT ⟨hc, hneq⟩).elim
  filter_upwards [best, Filter.eventually_all.mpr other] with t ht hother
  exact ⟨hS, ht, hother⟩

theorem empirical_tendsto_of_iid {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → Pattern) (p : Law)
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ)
    (hprob : ∀ i x, (μ {ω | X i ω = x}).toReal = p x) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => empirical X n ω) atTop (𝓝 p) := by
  classical
  have identical (i : ℕ) : IdentDistrib (X i) (X 0) μ μ := by
    refine ⟨(hX i).aemeasurable, (hX 0).aemeasurable, ?_⟩
    apply Measure.ext_of_singleton
    intro x
    rw [Measure.map_apply (hX i) (measurableSet_singleton x),
      Measure.map_apply (hX 0) (measurableSet_singleton x)]
    have hr := congrArg ENNReal.ofReal ((hprob i x).trans (hprob 0 x).symm)
    simpa only [ENNReal.ofReal_toReal (measure_ne_top _ _), Set.preimage, Set.mem_singleton_iff] using hr
  have coordinate (x : Pattern) :
      ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => empirical X n ω x) atTop (𝓝 (p x)) := by
    let indicator : Pattern → ℝ := ({x} : Set Pattern).indicator (fun _ => 1)
    have hmeas : Measurable indicator := measurable_const.indicator (measurableSet_singleton x)
    have hh : (fun ω => indicator (X 0 ω)) = {ω | X 0 ω = x}.indicator (fun _ => 1) := by
      funext ω
      simp only [indicator, Set.indicator_apply, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    have hset : MeasurableSet {ω | X 0 ω = x} := (hX 0) (measurableSet_singleton x)
    have hmain := strong_law_ae_real (fun i ω => indicator (X i ω))
      (by rw [hh]; exact (integrable_const _).indicator hset)
      (fun i j hij => (hindep.indepFun hij).comp hmeas hmeas)
      (fun i => (identical i).comp hmeas)
    have hint : (∫ ω, indicator (X 0 ω) ∂μ) = p x := by
      rw [hh, integral_indicator hset, setIntegral_const]
      simpa [measureReal_def] using hprob 0 x
    rw [hint] at hmain
    simpa only [empirical, indicator, Set.indicator_apply, Set.mem_singleton_iff] using hmain
  filter_upwards [ae_all_iff.mpr coordinate] with ω hω
  exact tendsto_pi_nhds.mpr hω

private theorem empirical_mass {Ω : Type*} (X : ℕ → Ω → Pattern)
    (n : ℕ) (hn : n ≠ 0) (ω : Ω) :
    (∑ x, empirical X n ω x) = 1 := by
  unfold empirical
  rw [← Finset.sum_div, Finset.sum_comm]
  simp [Nat.cast_ne_zero.mpr hn]

theorem inconsistency_of_open_wrong_split {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → Pattern) (p : Law) (output : ℕ → Ω → Finset Split)
    (hp : positiveLaw p) (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ)
    (hprob : ∀ i x, (μ {ω | X i ω = x}).toReal = p x)
    (hlocal : ∃ ρ : ℝ, 0 < ρ ∧ ∀ q : Law, positiveLaw q →
      (∀ x, |q x - p x| < ρ) → firstStep q wrongCherry)
    (hkeep : ∀ n ω S, firstStep (empirical X n ω) S → containsSplit (output n ω) S)
    (hset : ∀ n, MeasurableSet {ω | sameSplits (output n ω) trueSplits}) :
    (∀ᵐ ω ∂μ, ∀ᶠ n in atTop, firstStep (empirical X n ω) wrongCherry ∧
      ¬sameSplits (output n ω) trueSplits) ∧
    Tendsto (fun n => (μ {ω | sameSplits (output n ω) trueSplits}).toReal)
      atTop (𝓝 (0 : ℝ)) := by
  obtain ⟨ρ, hρ, hopen⟩ := hlocal
  have hmiss : ¬containsSplit trueSplits wrongCherry := by unfold containsSplit; decide
  have eventual : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, firstStep (empirical X n ω) wrongCherry ∧
      ¬sameSplits (output n ω) trueSplits := by
    filter_upwards [empirical_tendsto_of_iid μ X p hX hindep hprob] with ω hω
    have close (x : Pattern) : ∀ᶠ n in atTop,
        |empirical X n ω x - p x| < ρ ∧ 0 < empirical X n ω x := by
      have hx := tendsto_pi_nhds.mp hω x
      have hpos := hx.eventually (Ioi_mem_nhds (hp.1 x))
      filter_upwards [Metric.tendsto_nhds.mp hx ρ hρ, hpos] with n hnear hn
      exact ⟨by simpa only [Real.dist_eq] using hnear, hn⟩
    filter_upwards [Filter.eventually_all.mpr close, eventually_gt_atTop 0] with n hn hn'
    have hstep := hopen _ ⟨fun x => (hn x).2, empirical_mass X n hn'.ne' ω⟩ (fun x => (hn x).1)
    exact ⟨hstep, fun heq => hmiss ((heq wrongCherry).mp (hkeep n ω wrongCherry hstep))⟩
  refine ⟨eventual, ?_⟩
  have hlim := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
    (μ := μ) (A := ∅) MeasurableSet.empty hset (eventual.mono fun _ h =>
      h.mono fun _ hn => by simpa using hn.2)
  have hzero : Tendsto (fun n => μ {ω | sameSplits (output n ω) trueSplits})
      atTop (𝓝 0) := by simpa using hlim
  simpa only [Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hzero

end StarDecomposition
