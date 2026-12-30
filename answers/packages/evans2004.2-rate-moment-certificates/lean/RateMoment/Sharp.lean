module

public import RateMoment.Main

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace RateMoment

open Filter Topology

/-- `prop:envelope` Strict lower bound at nontrivial variance. -/
theorem strict_lower {ι : Type*} [Fintype ι] (μ : RateLaw ι)
    (hμ : 1 < secondMoment μ) {t : ℝ} (ht : 0 < t) :
    Real.exp (-t) < correlation μ t := by
  have hn : ∃ i, 0 < μ.weight i ∧ μ.rate i ≠ 1 := by
    by_contra! h
    have he : secondMoment μ = ∑ i, μ.weight i := by
      apply Finset.sum_congr rfl
      intro i _
      rcases (μ.weight_nonneg i).eq_or_lt with h0 | hp
      · rw [← h0,zero_mul]
      · rw [h i hp,one_pow,mul_one]
    rw [he,μ.total] at hμ
    exact (lt_irrefl _) hμ
  obtain ⟨i,hi,hr⟩ := hn
  have hmean : (∑ j, μ.weight j * (-t * μ.rate j)) = -t := by
    simp only [mul_left_comm _ (-t),← Finset.mul_sum,μ.mean,mul_one]
  have he : -t * μ.rate i ≠ ∑ j, μ.weight j * (-t * μ.rate j) := by
    rw [hmean]
    exact fun h => hr (mul_left_cancel₀ (neg_ne_zero.mpr ht.ne') (h.trans (mul_one _).symm))
  simpa only [correlation,hmean] using weighted_jensen_strict μ.weight
    (fun j => -t * μ.rate j) μ.weight_nonneg μ.total i hi he

theorem interior_witness {M t c : ℝ} (hM : 1 < M) (ht : 0 < t)
    (hlo : Real.exp (-t) < c) (hup : c < upperEnvelope M t) :
    ∃ μ : RateLaw (Fin 2), Positive μ ∧ secondMoment μ = M ∧ correlation μ t = c := by
  have ha : ∀ᶠ a : ℝ in 𝓝 1, 0 < a ∧ Real.exp (-t*a) < c := by
    apply (lt_mem_nhds zero_lt_one).and
    apply ContinuousAt.eventually_lt _ continuousAt_const
    · simpa using hlo
    · fun_prop
  obtain ⟨δ,hδ,hnear⟩ := Metric.eventually_nhds_iff.mp ha
  let b := 1 - δ/2
  have hb : b < 1 := by dsimp [b]; linarith
  obtain ⟨hb0,hbc⟩ := hnear (show dist b 1 < δ by
    rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hb)]
    dsimp [b]
    linarith)
  have hf : positiveLaplace M b t < c := by
    have hle : Real.exp (-t * positiveRate M b) ≤ Real.exp (-t*b) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hb.trans (positiveRate_gt_one hM hb)).le
        (neg_nonpos.mpr ht.le))
    have hz := mul_le_mul_of_nonneg_left hle (positiveWeight_bounds hM hb).1.le
    unfold positiveLaplace
    linarith
  have hc : ContinuousOn (fun a => positiveLaplace M a t) (Set.Icc 0 b) := by
    intro a ha
    have ha1 := ha.2.trans_lt hb
    have hn : 1 - a ≠ 0 := by linarith
    have hd : positiveRate M a - a ≠ 0 := by linarith [positiveRate_gt_one hM ha1]
    have hb' : ContinuousAt (positiveRate M) a := by
      unfold positiveRate
      fun_prop (disch := exact hn)
    have hq : ContinuousAt (positiveWeight M) a := by
      unfold positiveWeight
      fun_prop (disch := exact hd)
    apply ContinuousAt.continuousWithinAt
    unfold positiveLaplace
    fun_prop
  obtain ⟨a,ha',he⟩ := intermediate_value_Icc' hb0.le hc
    (show c ∈ Set.Icc _ _ from ⟨hf.le,by rw [positiveLaplace_zero]; exact hup.le⟩)
  change positiveLaplace M a t = c at he
  have ha0 : 0 < a := ha'.1.lt_of_ne (by
    intro hh
    rw [← hh,positiveLaplace_zero] at he
    exact hup.ne' he)
  have ha1 := ha'.2.trans_lt hb
  exact ⟨positiveSpike M a hM ha0 ha1, positiveSpike_positive hM ha0 ha1,
    positiveSpike_moment hM ha0 ha1,(positiveSpike_correlation hM ha0 ha1 t).trans he⟩

/-- `thm:exact` Exact second moment removes the nontrivial lower endpoint. -/
theorem exact_second_iff (positive : Bool) {M t c : ℝ} (hM : 1 < M) (ht : 0 < t) :
    (∃ (n : ℕ) (μ : RateLaw (Fin n)), (positive = true → Positive μ) ∧
       secondMoment μ = M ∧ correlation μ t = c) ↔
      Real.exp (-t) < c ∧ c ≤ upperEnvelope M t ∧ (positive = true → c < upperEnvelope M t) := by
  constructor
  · rintro ⟨_,μ,hp,hm,rfl⟩
    exact ⟨strict_lower μ (by rwa [hm]) ht, correlation_upper μ hM.le hm.le ht.le,
      fun he => correlation_upper_strict μ (hp he) hM hm.le ht⟩
  · rintro ⟨hl,hu,hp⟩
    rcases hu.eq_or_lt with he | hu'
    · exact ⟨2,spike M hM.le,fun h => (he.not_lt (hp h)).elim,spike_moment _,
        (spike_correlation _ _).trans he.symm⟩
    · obtain ⟨μ,hq,hm,hc⟩ := interior_witness hM ht hl hu'
      exact ⟨2,μ,fun _ => hq,hm,hc⟩

/-- `thm:exact` A feasible contrast needs at most two rates. -/
theorem two_rates (positive : Bool) {M t c : ℝ} (hM : 1 ≤ M) (ht : 0 ≤ t)
    (hl : Real.exp (-t) ≤ c) (hu : c ≤ upperEnvelope M t)
    (hp : positive = true → 1 < M → 0 < t → c < upperEnvelope M t) :
    ∃ μ : RateLaw (Fin 2), (positive = true → Positive μ) ∧ secondMoment μ ≤ M ∧
      (Real.exp (-t) < c → secondMoment μ = M) ∧ correlation μ t = c := by
  rcases hl.eq_or_lt with he | hl'
  · refine ⟨spike 1 le_rfl,fun _ => ?_,by rwa [spike_moment],fun h => (he.not_lt h).elim,?_⟩
    · intro i hi
      fin_cases i <;> norm_num [spike] at *
    · simpa [spike_correlation,upperEnvelope] using he
  have hm : 1 < M := hM.lt_of_ne (by
    intro h
    rw [← h] at hu
    exact hl'.not_ge (by simpa [upperEnvelope] using hu))
  have ht' : 0 < t := ht.lt_of_ne (by
    intro h
    have := hl'.trans_le hu
    rw [← h] at this
    simp [upperEnvelope] at this)
  rcases hu.eq_or_lt with he | hu'
  · exact ⟨spike M hM,fun h => (he.not_lt (hp h hm ht')).elim,(spike_moment hM).le,
      fun _ => spike_moment _,(spike_correlation _ _).trans he.symm⟩
  · obtain ⟨μ,hq,hm',hc⟩ := interior_witness hm ht' hl' hu'
    exact ⟨μ,fun _ => hq,hm'.le,fun _ => hm',hc⟩

/-- `thm:times` Strict upper endpoint for positive rates. -/
theorem positive_length_iff {M t c : ℝ} (hM : 1 < M) (hc : 0 < c) (hc1 : c < 1) :
    PositiveAttainable M t c ↔
      -Real.log c ≤ t ∧ (1 - M * (1 - c) ≤ 0 ∨
        t < -Real.log (1 - M * (1 - c)) / M) := by
  have hp : 0 < M := by linarith
  have he : M * upperEnvelope M t = M - 1 + Real.exp (-M * t) := by
    unfold upperEnvelope
    field_simp
  have hi : c < upperEnvelope M t ↔ 1 - M * (1 - c) < Real.exp (-M * t) := by
    rw [← mul_lt_mul_iff_right₀ hp,he]
    constructor <;> intro h <;> nlinarith
  have hu (z : ℝ) (hz : 0 < z) :
      z < Real.exp (-M * t) ↔ t < -Real.log z / M := by
    rw [← Real.log_lt_iff_lt_exp hz,lt_div_iff₀ hp]
    constructor <;> intro h <;> nlinarith
  have hlog := Real.log_neg hc hc1
  by_cases ht : 0 < t
  · rw [positive_attainable_iff hM ht,exp_lower_iff hc,hi]
    by_cases hz : 1 - M * (1 - c) ≤ 0
    · simp [hz,hz.trans_lt (Real.exp_pos _)]
    · rw [hu _ (lt_of_not_ge hz),or_iff_right hz]
  · constructor
    · rintro ⟨ht',_,μ,_,_,h⟩
      have ht0 : t = 0 := by linarith
      rw [ht0,correlation_zero] at h
      exact (hc1.ne' h).elim
    · rintro ⟨hl,_⟩
      linarith

/-- `prop:nonuniform` Positive rates suffice for nonuniformity. -/
theorem positive_close_readouts {ε : ℝ} (hε : 0 < ε) :
    ∃ μ : RateLaw (Fin 2), Positive μ ∧ |correlation μ 1 - correlation μ 2| < ε := by
  let M := 1 + 2 / ε
  have hm : 1 < M := by unfold M; exact lt_add_of_pos_right _ (by positivity)
  have hp : 0 < M := by linarith
  have hi : 1 / M < ε := by
    rw [div_lt_iff₀ hp]
    unfold M
    rw [mul_add,mul_div_cancel₀ _ hε.ne']
    linarith
  have hu : 1 - ε < upperEnvelope M 2 := by
    unfold upperEnvelope
    linarith [div_pos (Real.exp_pos (-M * 2)) hp]
  obtain ⟨a,h0,h1,hc⟩ := positive_approaches_upper hm hu
  let μ := positiveSpike M a hm h0 h1
  have hl : 1 - ε < correlation μ 2 := hc
  have hm' := (positiveSpike_moment hm h0 h1).le
  have hd := correlation_drop μ hm' (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (1:ℝ) ≤ 2)
  have h2 : 0 ≤ (2-1) * Real.exp (-M * 2) := by positivity
  have ht := correlation_le_one μ (by norm_num : (0:ℝ) ≤ 1)
  exact ⟨μ,positiveSpike_positive _ _ _,abs_lt.mpr ⟨by linarith,by linarith⟩⟩

end RateMoment
