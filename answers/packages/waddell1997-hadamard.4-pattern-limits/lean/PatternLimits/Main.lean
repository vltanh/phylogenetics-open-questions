import PatternLimits.Defs

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology
open PatternLimits

namespace PatternLimitsChallenge

variable {S A Ω : Type*} [Fintype S] [Fintype A] [MeasurableSpace Ω]

theorem measurable_frequency (m : Model S A Ω) (n : ℕ) (a : A) :
    Measurable (frequency m.observed n a) := by
  classical
  unfold frequency
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro i _
  exact Measurable.ite (m.measurable_observed i a) measurable_const measurable_const

/-- The prescribed limit criterion under the closed class entry and frequency laws. -/
theorem prescribed_frequency_limit_of_classwise
    (m : Model S A Ω) (p : A → ℝ)
    (hEntry : ∀ C, ReachableClass m.initial m.kernel C → 0 < m.law (entered m C))
    (hCover : ∀ᵐ ω ∂m.law, ∃ C, ReachableClass m.initial m.kernel C ∧ ω ∈ entered m C)
    (hStationary : ∀ C, ReachableClass m.initial m.kernel C →
      ∃ π, StationaryOn m.kernel C π)
    (hClasswise : ∀ C, ReachableClass m.initial m.kernel C →
      ∀ π, StationaryOn m.kernel C π →
        ∀ᵐ ω ∂m.law, ω ∈ entered m C →
          FrequenciesConverge m (classPattern m.emission π) ω) :
    let agrees := ∀ C, ReachableClass m.initial m.kernel C →
      ∀ π, StationaryOn m.kernel C π → classPattern m.emission π = p
    ((∀ᵐ ω ∂m.law, FrequenciesConverge m p ω) ↔ agrees) ∧
      (FrequenciesConvergeInProbability m p ↔ agrees) := by
  classical
  let : IsFiniteMeasure m.law := ⟨by rw [m.mass_one]; exact ENNReal.one_lt_top⟩
  let agrees := ∀ C, ReachableClass m.initial m.kernel C →
    ∀ π, StationaryOn m.kernel C π → classPattern m.emission π = p
  change ((_ ↔ agrees) ∧ (_ ↔ agrees))
  have ae_from_agreement (h : agrees) : ∀ᵐ ω ∂m.law, FrequenciesConverge m p ω := by
    have every_class (C : Set S) :
        ∀ᵐ ω ∂m.law, ReachableClass m.initial m.kernel C →
          ω ∈ entered m C → FrequenciesConverge m p ω := by
      by_cases hC : ReachableClass m.initial m.kernel C
      · obtain ⟨π, hπ⟩ := hStationary C hC
        filter_upwards [hClasswise C hC π hπ] with ω hω _ hEntered
        simpa only [h C hC π hπ] using hω hEntered
      · exact Filter.Eventually.of_forall (fun _ hReach => (hC hReach).elim)
    have ae_every_class :
        ∀ᵐ ω ∂m.law, ∀ C, ReachableClass m.initial m.kernel C →
          ω ∈ entered m C → FrequenciesConverge m p ω :=
      ae_all_iff.mpr every_class
    filter_upwards [hCover, ae_every_class] with ω hω hClasses
    obtain ⟨C, hC, hEntered⟩ := hω
    exact hClasses C hC hEntered
  have in_probability_from_ae (h : ∀ᵐ ω ∂m.law, FrequenciesConverge m p ω) :
      FrequenciesConvergeInProbability m p := by
    intro a
    have hp : TendstoInMeasure m.law (fun n => frequency m.observed n a)
        atTop (fun _ => p a) :=
      tendstoInMeasure_of_tendsto_ae
        (fun n => (measurable_frequency m n a).aestronglyMeasurable)
        (h.mono fun _ hω => hω a)
    simpa only [Real.norm_eq_abs] using tendstoInMeasure_iff_norm.mp hp
  have agreement_from_in_probability (h : FrequenciesConvergeInProbability m p) :
      agrees := by
    intro C hC π hπ
    funext a
    have hp : TendstoInMeasure m.law (fun n => frequency m.observed n a)
        atTop (fun _ => p a) :=
      tendstoInMeasure_iff_norm.mpr (by simpa only [Real.norm_eq_abs] using h a)
    obtain ⟨subseq, hSubseq, hAe⟩ := hp.exists_seq_tendsto_ae
    by_contra hDifferent
    have hOutside : ∀ᵐ ω ∂m.law, ω ∉ entered m C := by
      filter_upwards [hAe, hClasswise C hC π hπ] with ω hω hClass hEntered
      exact hDifferent (tendsto_nhds_unique
        (((hClass hEntered) a).comp hSubseq.tendsto_atTop) hω)
    have hNull : m.law (entered m C) = 0 := by
      simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hOutside
    exact (ne_of_gt (hEntry C hC)) hNull
  exact ⟨⟨fun h => agreement_from_in_probability (in_probability_from_ae h),
      ae_from_agreement⟩,
    ⟨agreement_from_in_probability, fun h => in_probability_from_ae (ae_from_agreement h)⟩⟩

/-- Every refresh row is a probability law. -/
theorem refresh_row (π : S → ℝ) (hπ : IsLaw π) (ρ : ℝ) (hρ : ρ ∈ Set.Icc 0 1) (x : S) :
    IsLaw (refresh ρ π x) := by
  classical
  refine ⟨?_, ?_⟩
  · intro y
    unfold refresh
    exact add_nonneg
      (mul_nonneg (sub_nonneg.mpr hρ.2) (by split <;> norm_num))
      (mul_nonneg hρ.1 (hπ.1 y))
  · simp only [refresh, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, mul_one, hπ.2]
    ring

/-- Refresh preserves the source distribution. -/
theorem refresh_stationary (π : S → ℝ) (hπ : IsLaw π) (ρ : ℝ) (y : S) :
    ∑ x, π x * refresh ρ π x y = π y := by
  classical
  unfold refresh
  simp only [mul_add, ← mul_assoc _ ρ (π y),
    Finset.sum_add_distrib, ← Finset.sum_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, hπ.2, one_mul]
  ring

/-- The support is the unique reachable closed class for a positive refresh probability. -/
theorem positive_refresh_class (π : S → ℝ) (hπ : IsLaw π) (ρ : ℝ)
    (hρ : ρ ∈ Set.Ioc 0 1) (C : Set S) :
    ReachableClass π (refresh ρ π) C ↔ C = {s | 0 < π s} := by
  classical
  let support : Set S := {s | 0 < π s}
  have support_nonempty : support.Nonempty := by
    by_contra h
    have hZero (s : S) : π s = 0 := by
      apply le_antisymm _ (hπ.1 s)
      exact le_of_not_gt fun hp => h ⟨s, hp⟩
    have total := hπ.2
    simp [hZero] at total
  have positive_to_support (x y : S) (hy : y ∈ support) : 0 < refresh ρ π x y := by
    unfold refresh
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr hρ.2) (by split <;> norm_num)) (mul_pos hρ.1 hy)
  have support_closed (x : S) (hx : x ∈ support) (y : S) (hxy : 0 < refresh ρ π x y) :
      y ∈ support := by
    by_cases h : x = y
    · simpa [h] using hx
    · simp only [refresh, h, ite_false, mul_zero, zero_add] at hxy
      exact pos_of_mul_pos_right hxy hρ.1.le
  have support_reaches (x y : S) (hx : x ∈ support) (hr : Reaches (refresh ρ π) x y) :
      y ∈ support := by
    induction hr with
    | refl => exact hx
    | tail _ hstep ih => exact support_closed _ ih _ hstep
  constructor
  · rintro ⟨⟨_, hConnected, hClosed⟩, x, y, hx, hy, hReach⟩
    apply Set.Subset.antisymm
    · intro z hz
      exact support_reaches y z (support_reaches x y hx hReach) (hConnected y hy z hz)
    · intro z hz
      exact hClosed y hy z (positive_to_support y z hz)
  · intro hC
    subst C
    obtain ⟨x, hx⟩ := support_nonempty
    exact ⟨⟨⟨x, hx⟩, fun x _ y hy => Relation.ReflTransGen.single (positive_to_support x y hy),
      support_closed⟩, x, x, hx, hx, Relation.ReflTransGen.refl⟩

omit [Fintype S] in
/-- The reachable closed classes for zero refresh are the supported singletons. -/
theorem zero_refresh_class (π : S → ℝ) (C : Set S) :
    ReachableClass π (refresh 0 π) C ↔ ∃ x, 0 < π x ∧ C = {x} := by
  classical
  have step_eq (x y : S) (h : 0 < refresh 0 π x y) : x = y := by
    by_contra hne
    simp [refresh, hne] at h
  have reaches_eq (x y : S) (hr : Reaches (refresh 0 π) x y) : x = y := by
    induction hr with
    | refl => rfl
    | tail _ hstep ih => exact ih.trans (step_eq _ _ hstep)
  constructor
  · rintro ⟨⟨_, hConnected, _⟩, x, y, hx, hy, hReach⟩
    obtain rfl := reaches_eq x y hReach
    exact ⟨x, hx, Set.Subset.antisymm (fun z hz =>
      Set.mem_singleton_iff.mpr (reaches_eq z x (hConnected z hz x hy)))
      (Set.singleton_subset_iff.mpr hy)⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨⟨x, rfl⟩, ?_, ?_⟩, x, x, hx, rfl, Relation.ReflTransGen.refl⟩
    · simpa [Reaches] using
        (Relation.ReflTransGen.refl : Reaches (refresh 0 π) x x)
    · intro y hy z hstep
      exact (step_eq y z hstep) ▸ hy

private theorem refresh_mul (π : S → ℝ) (hπ : IsLaw π) (α β : ℝ) :
    Matrix.of (refresh α π) * Matrix.of (refresh β π) =
      Matrix.of (refresh (1 - (1 - α) * (1 - β)) π) := by
  classical
  ext x y
  rw [Matrix.mul_apply]
  change (∑ z, refresh α π x z * refresh β π z y) = _
  calc
    _ = ∑ z, ((1 - α) * (if x = z then refresh β π z y else 0) +
        α * (π z * refresh β π z y)) := by
      apply Finset.sum_congr rfl
      intro z _
      by_cases h : x = z <;> simp [refresh, h] <;> ring
    _ = (1 - α) * refresh β π x y + α * π y := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, refresh_stationary π hπ β y]
    _ = _ := by
      change _ = refresh (1 - (1 - α) * (1 - β)) π x y
      unfold refresh
      ring

/-- The lag transition of a refresh chain is a refresh kernel with the compounded parameter. -/
theorem refresh_power [DecidableEq S] (π : S → ℝ) (hπ : IsLaw π) (ρ : ℝ) (j : ℕ) :
    Matrix.of (refresh ρ π) ^ j =
      Matrix.of (refresh (1 - (1 - ρ)^j) π) := by
  classical
  induction j with
  | zero =>
    ext x y
    simp [Matrix.one_apply, refresh, eq_comm]
  | succ j ih =>
    rw [pow_succ, ih, refresh_mul π hπ, pow_succ, sub_sub_cancel]

private theorem refresh_weighted_sum (π : S → ℝ) (ρ : ℝ) (g : S → ℝ) (s : S) :
    ∑ t, refresh ρ π s t * g t =
      (1 - ρ) * g s + ρ * ∑ t, π t * g t := by
  classical
  simp only [refresh, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The covariance of a centered emission observable in the stationary lag moment formula. -/
theorem refresh_lag_covariance [DecidableEq S] (π : S → ℝ) (hπ : IsLaw π) (ρ : ℝ) (g : S → ℝ) (j : ℕ) :
    let p := ∑ s, π s * g s
    (∑ s, π s * g s * ∑ t, (Matrix.of (refresh ρ π) ^ j) s t * g t) - p^2 =
      (1 - ρ)^j * ∑ s, π s * (g s - p)^2 := by
  dsimp
  let p := ∑ s, π s * g s
  let c := (1 - ρ)^j
  have hsum : ∑ s, π s * g s = p := rfl
  have hVar : ∑ s, π s * (g s - p)^2 = (∑ s, π s * (g s)^2) - p^2 := by
    calc
      _ = ∑ s, (π s * (g s)^2 - (π s * g s) * (2 * p) + π s * p^2) := by
        apply Finset.sum_congr rfl
        intro s _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
          ← Finset.sum_mul, hπ.2, hsum]
        ring
  rw [refresh_power π hπ ρ j]
  change (∑ s, π s * g s * ∑ t, refresh (1 - c) π s t * g t) - p^2 =
    c * ∑ s, π s * (g s - p)^2
  simp_rw [refresh_weighted_sum, sub_sub_cancel, hsum]
  rw [hVar]
  have hExpand :
      ∑ s, π s * g s * (c * g s + (1 - c) * p) =
        c * (∑ s, π s * (g s)^2) + (1 - c) * p^2 := by
    calc
      _ = ∑ s, (c * (π s * (g s)^2) + ((1 - c) * p) * (π s * g s)) := by
        apply Finset.sum_congr rfl
        intro s _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum]
        ring
  rw [hExpand]
  ring

/-- Zero variance is equivalent to equality of the emission observable on the supported regimes. -/
theorem refresh_zero_variance (π : S → ℝ) (hπ : IsLaw π) (g : S → ℝ) :
    let p := ∑ s, π s * g s
    (∑ s, π s * (g s - p)^2) = 0 ↔ ∀ s, 0 < π s → g s = p := by
  classical
  dsimp
  let p := ∑ s, π s * g s
  change (∑ s, π s * (g s - p)^2) = 0 ↔ ∀ s, 0 < π s → g s = p
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun s _ => mul_nonneg (hπ.1 s) (sq_nonneg _))]
  simp only [Finset.mem_univ, true_implies]
  constructor
  · intro h s hPositive
    have hSq := (mul_eq_zero.mp (h s)).resolve_left (ne_of_gt hPositive)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hSq)
  · intro h s
    by_cases hs : 0 < π s
    · simp [h s hs]
    · have hZero := le_antisymm (le_of_not_gt hs) (hπ.1 s)
      simp [hZero]

/-- The two conditional mismatch values and their equal-weight mixture at the example length. -/
theorem binary_mismatch_values :
    b (1 / 2) (Real.log 2) = 1 / 4 ∧ b (3 / 2) (Real.log 2) = 7 / 16 ∧
      mixedMismatch (Real.log 2) = 11 / 32 := by
  have hlog : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have hLow : -2 * (1 / 2 : ℝ) * Real.log 2 = -Real.log 2 := by ring
  have hHigh : -2 * (3 / 2 : ℝ) * Real.log 2 = -(3 * Real.log 2) := by ring
  have h1 : b (1 / 2) (Real.log 2) = 1 / 4 := by
    rw [b, hLow, Real.exp_neg, hlog]
    norm_num
  have h2 : b (3 / 2) (Real.log 2) = 7 / 16 := by
    rw [b, hHigh, Real.exp_neg, show (3 : ℝ) * Real.log 2 = (3 : ℕ) * Real.log 2 by norm_num,
      Real.exp_natCast_mul, hlog]
    norm_num
  refine ⟨h1, h2, ?_⟩
  rw [mixedMismatch, h1, h2]
  norm_num

private theorem strictMono_b {rate : ℝ} (hr : 0 < rate) : StrictMono (b rate) := by
  intro x y hxy
  have he : Real.exp (-2 * rate * y) < Real.exp (-2 * rate * x) := by
    apply Real.exp_lt_exp.mpr
    have hMul := mul_lt_mul_of_neg_left hxy (show -2 * rate < 0 by linarith)
    exact hMul
  unfold b
  linarith

theorem mixedMismatch_strictMono : StrictMono mixedMismatch := by
  intro x y hxy
  have h1 := strictMono_b (rate := 1 / 2) (by norm_num) hxy
  have h2 := strictMono_b (rate := 3 / 2) (by norm_num) hxy
  unfold mixedMismatch
  linarith

theorem mixedMismatch_continuous : Continuous mixedMismatch := by
  unfold mixedMismatch b
  fun_prop

/-- The totalized inverse agrees with the original length at every attainable mismatch. -/
theorem distanceEstimate_round_trip (t : ℝ) (ht : 0 ≤ t) :
    distanceEstimate (mixedMismatch t) = t := by
  have attainable : ∃ u : ℝ, 0 ≤ u ∧ mixedMismatch u = mixedMismatch t :=
    ⟨t, ht, rfl⟩
  unfold distanceEstimate
  rw [dite_eq_left attainable]
  exact mixedMismatch_strictMono.injective (Classical.choose_spec attainable).2

/-- The two zero-refresh limiting inverse values lie on opposite sides of the true length. -/
theorem binary_inverse_separation :
    distanceEstimate (1 / 4) < Real.log 2 ∧ Real.log 2 < distanceEstimate (7 / 16) := by
  have hLog16 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  have hZero : mixedMismatch 0 = 0 := by simp [mixedMismatch, b]
  have hAt16 : b (1 / 2) (Real.log 16) = 15 / 32 := by
    have hArg : -2 * (1 / 2 : ℝ) * Real.log 16 = -Real.log 16 := by ring
    rw [b, hArg, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 16)]
    norm_num
  have hBounds : 7 / 16 < mixedMismatch (Real.log 16) := by
    have hRate : -2 * (3 / 2 : ℝ) * Real.log 16 ≤ -2 * (1 / 2) * Real.log 16 := by linarith
    have hExp := Real.exp_le_exp.mpr hRate
    have hB : b (1 / 2) (Real.log 16) ≤ b (3 / 2) (Real.log 16) := by
      unfold b
      linarith
    rw [mixedMismatch, hAt16] at *
    linarith
  have hImage := intermediate_value_Icc hLog16 mixedMismatch_continuous.continuousOn
  obtain ⟨low, hLow, hLowEq⟩ := hImage (show (1 / 4 : ℝ) ∈
    Set.Icc (mixedMismatch 0) (mixedMismatch (Real.log 16)) by
      rw [hZero]
      constructor <;> linarith)
  obtain ⟨high, hHigh, hHighEq⟩ := hImage (show (7 / 16 : ℝ) ∈
    Set.Icc (mixedMismatch 0) (mixedMismatch (Real.log 16)) by
      rw [hZero]
      constructor <;> linarith)
  rw [← hLowEq, ← hHighEq, distanceEstimate_round_trip low hLow.1,
    distanceEstimate_round_trip high hHigh.1]
  apply And.intro <;> apply mixedMismatch_strictMono.lt_iff_lt.mp
  · linarith [binary_mismatch_values.2.2]
  · linarith [binary_mismatch_values.2.2]

/-- Empirical frequencies tending to an interior mismatch give the corresponding distance limit. -/
theorem distanceEstimate_tendsto {f : ℕ → ℝ} {t : ℝ} (ht : 0 < t)
    (hf : Tendsto f atTop (𝓝 (mixedMismatch t))) :
    Tendsto (fun n => distanceEstimate (f n)) atTop (𝓝 t) := by
  have invert_between {u v q : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
      (hq : q ∈ Set.Icc (mixedMismatch u) (mixedMismatch v)) :
      distanceEstimate q ∈ Set.Icc u v := by
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc huv mixedMismatch_continuous.continuousOn hq
    simpa only [distanceEstimate_round_trip s (hu.trans hs.1)] using hs
  apply tendsto_order.2
  constructor
  · intro a ha
    let u := max 0 ((a + t) / 2)
    have hu : 0 ≤ u := le_max_left _ _
    have hLess : u < t := max_lt ht (by linarith)
    have hAbove : a < u := lt_of_lt_of_le (by linarith : a < (a + t) / 2) (le_max_right _ _)
    have hLow := (tendsto_order.1 hf).1 _ (mixedMismatch_strictMono hLess)
    have hHigh := (tendsto_order.1 hf).2 _ (mixedMismatch_strictMono (lt_add_one t))
    filter_upwards [hLow, hHigh] with n h₁ h₂
    exact hAbove.trans_le (invert_between hu (hLess.le.trans (lt_add_one t).le)
      ⟨h₁.le, h₂.le⟩).1
  · intro a ha
    let v := (t + a) / 2
    have hMore : t < v := by dsimp [v]; linarith
    have hBelow : v < a := by dsimp [v]; linarith
    have hLow := (tendsto_order.1 hf).1 _ (mixedMismatch_strictMono ht)
    have hHigh := (tendsto_order.1 hf).2 _ (mixedMismatch_strictMono hMore)
    filter_upwards [hLow, hHigh] with n h₁ h₂
    exact (invert_between le_rfl (ht.le.trans hMore.le) ⟨h₁.le, h₂.le⟩).2.trans_lt hBelow

end PatternLimitsChallenge
