import ThresholdCalibration.Defs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThresholdCalibration

/-- Proposition 2.1: this is an event decomposition, not a modeling assumption. -/
theorem source_residual (D : SiteLaw) : triplet D - quartet14 D = residual D := by
  norm_num [triplet, quartet14, residual, Fin.sum_univ_succ]
  ring

theorem residual_nonneg {D : SiteLaw} (hD : ∀ a b c d, 0 ≤ D a b c d) :
    0 ≤ residual D := by
  apply Finset.sum_nonneg
  intro a _
  apply Finset.sum_nonneg
  intro b _
  apply Finset.sum_nonneg
  intro c _
  split_ifs <;> first | exact le_rfl | exact hD _ _ _ _

theorem pendant_nonneg {D : SiteLaw} (hD : ∀ a b c d, 0 ≤ D a b c d) :
    0 ≤ pendant D := by
  exact le_min (residual_nonneg hD)
    (le_min (residual_nonneg (fun a b c d => hD a b d c))
      (residual_nonneg (fun a b c d => hD a d b c)))

theorem residual_pos {D : SiteLaw} (hD : ∀ a b c d, 0 < D a b c d) : 0 < residual D := by
  have hn : ∀ a b c : State, 0 ≤ (if a = b ∨ a = c then 0 else D a b b c) := by
    intro a b c
    split_ifs <;> first | exact le_rfl | exact (hD _ _ _ _).le
  have h1 : D 0 1 1 1 ≤ ∑ c : State,
      if (0 : State) = 1 ∨ (0 : State) = c then 0 else D 0 1 1 c := by
    simpa using Finset.single_le_sum (fun c _ => hn 0 1 c) (Finset.mem_univ (1 : State))
  have h2 : (∑ c : State, if (0 : State) = 1 ∨ (0 : State) = c then 0 else D 0 1 1 c) ≤
      ∑ b : State, ∑ c : State, if (0 : State) = b ∨ (0 : State) = c then 0 else D 0 b b c := by
    exact Finset.single_le_sum (fun b _ => Finset.sum_nonneg (fun c _ => hn 0 b c))
      (Finset.mem_univ (1 : State))
  have h3 : (∑ b : State, ∑ c : State,
      if (0 : State) = b ∨ (0 : State) = c then 0 else D 0 b b c) ≤ residual D := by
    exact Finset.single_le_sum
      (fun a _ => Finset.sum_nonneg (fun b _ => Finset.sum_nonneg (fun c _ => hn a b c)))
      (Finset.mem_univ (0 : State))
  exact lt_of_lt_of_le (hD 0 1 1 1) (h1.trans (h2.trans h3))

theorem pendant_pos {D : SiteLaw} (hD : ∀ a b c d, 0 < D a b c d) : 0 < pendant D := by
  exact lt_min (residual_pos hD)
    (lt_min (residual_pos (fun a b c d => hD a b d c))
      (residual_pos (fun a b c d => hD a d b c)))

theorem mean_pos {D : SiteLaw} (hD : ∀ a b c d, 0 < D a b c d) : 0 < pendantMean D := by
  have h1 := pendant_pos hD
  have h2 := pendant_pos (fun a b c d => hD b a c d)
  have h3 := pendant_pos (fun a b c d => hD b c a d)
  have h4 := pendant_pos (fun a b c d => hD b c d a)
  dsimp [pendantMean]
  linarith

/-- Theorem 2.2: exact cutoff interval, including its asymmetric endpoints. -/
theorem cutoff_interval (T F G m c : ℝ) (hm : 0 < m) :
    FilterSuccess T F G m c ↔ 100 * max F G / m < c ∧ c ≤ 100 * T / m := by
  rw [div_lt_iff₀ hm, le_div_iff₀ hm]
  constructor
  · rintro ⟨hT, hF, hG⟩
    constructor
    · rcases le_total F G with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    · linarith
  · rintro ⟨hF, hT⟩
    have h1 := le_max_left F G
    have h2 := le_max_right F G
    dsimp [FilterSuccess]
    constructor
    · linarith
    · constructor <;> linarith

theorem cutoff_exists (T F G m : ℝ) (hm : 0 < m) (hF : 0 ≤ max F G) :
    (∃ c : ℝ, 0 ≤ c ∧ FilterSuccess T F G m c) ↔ max F G < T := by
  constructor
  · rintro ⟨c, _, hT, h1, h2⟩
    exact max_lt_iff.mpr ⟨h1.trans_le hT, h2.trans_le hT⟩
  · intro h
    obtain ⟨r, hr1, hr2⟩ := exists_between h
    have hr : 0 ≤ r := hF.trans hr1.le
    refine ⟨100 * r / m, by positivity, ?_⟩
    have heq : (100 * r / m) * m / 100 = r := by field_simp [ne_of_gt hm]; ring
    dsimp [FilterSuccess]
    rw [heq]
    exact ⟨hr2.le, (le_max_left F G).trans_lt hr1, (le_max_right F G).trans_lt hr1⟩

/-- Proposition 3.1: the formulas are proved from the full finite-state law. -/
theorem jc_quartets (a b c d t : ℝ) :
    quartet12 (jcLaw a b c d t) = p12 a b c d t ∧
    quartet13 (jcLaw a b c d t) = p13 a b c d t ∧
    quartet14 (jcLaw a b c d t) = p14 a b c d t := by
  constructor
  · norm_num [quartet12, jcLaw, kernel, Fin.sum_univ_succ, p12,
      pairA, pairB, pairC, prod4, tripleSum]
    ring
  · constructor
    · norm_num [quartet13, jcLaw, kernel, Fin.sum_univ_succ, p13,
        pairA, pairB, pairC, prod4, tripleSum]
      ring
    · norm_num [quartet14, jcLaw, kernel, Fin.sum_univ_succ, p14,
        pairA, pairB, pairC, prod4, tripleSum]
      ring

theorem jc_triplet (a b c d t : ℝ) :
    triplet (jcLaw a b c d t) = triplePoly a b (c*t) := by
  norm_num [triplet, jcLaw, kernel, Fin.sum_univ_succ, triplePoly]
  ring

theorem jc_pendant (a b c d t : ℝ) :
    pendant (jcLaw a b c d t) =
      min (triplePoly a b (c*t) - p14 a b c d t)
        (min (triplePoly a b (d*t) - p13 a b c d t)
          (triplePoly (a*t) c d - p12 a b c d t)) := by
  have h1 : residual (jcLaw a b c d t) = triplePoly a b (c*t) - p14 a b c d t := by
    rw [← source_residual, jc_triplet, (jc_quartets a b c d t).2.2]
  have h2 : residual (fun u v w z => jcLaw a b c d t u v z w) =
      triplePoly a b (d*t) - p13 a b c d t := by
    norm_num [residual, jcLaw, kernel, Fin.sum_univ_succ, triplePoly, p13,
      pairA, pairB, pairC, prod4, tripleSum]
    ring
  have h3 : residual (fun u v w z => jcLaw a b c d t u z v w) =
      triplePoly (a*t) c d - p12 a b c d t := by
    norm_num [residual, jcLaw, kernel, Fin.sum_univ_succ, triplePoly, p12,
      pairA, pairB, pairC, prod4, tripleSum]
    ring
  exact congrArg₂ min h1 (congrArg₂ min h2 h3)

theorem kernel_pos {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) (a b : State) :
    0 < kernel x a b := by
  dsimp [kernel]
  split_ifs <;> linarith

theorem jc_positive {a b c d t : ℝ}
    (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b) (hb1 : b < 1)
    (hc : 0 ≤ c) (hc1 : c < 1) (hd : 0 ≤ d) (hd1 : d < 1)
    (ht : 0 ≤ t) (ht1 : t < 1) :
    ∀ u v w z, 0 < jcLaw a b c d t u v w z := by
  intro u v w z
  apply div_pos _ (by norm_num)
  apply Finset.sum_pos
  · intro i _
    apply Finset.sum_pos
    · intro j _
      exact mul_pos (mul_pos (mul_pos (mul_pos (kernel_pos ht ht1 _ _)
        (kernel_pos ha ha1 _ _)) (kernel_pos hb hb1 _ _))
        (kernel_pos hc hc1 _ _)) (kernel_pos hd hd1 _ _)
    · exact Finset.univ_nonempty
  · exact Finset.univ_nonempty

theorem jc_gaps (a b c d t : ℝ) :
    p12 a b c d t - p13 a b c d t =
      (3 / 16 : ℝ) * ((abc a b c d).1 - t * (abc a b c d).2.1) ∧
    p12 a b c d t - p14 a b c d t =
      (3 / 16 : ℝ) * ((abc a b c d).1 - t * (abc a b c d).2.2) := by
  constructor <;> dsimp [p12, p13, p14, abc, pairA, pairB, pairC, prod4, tripleSum] <;> ring

/-- Theorem 3.2: a complete boundary in all five JC fidelities. -/
theorem jc_feasibility (a b c d t : ℝ) (ht : 0 ≤ t) :
    max (quartet13 (jcLaw a b c d t)) (quartet14 (jcLaw a b c d t)) <
      quartet12 (jcLaw a b c d t) ↔
    t * max ((abc a b c d).2.1) ((abc a b c d).2.2) < (abc a b c d).1 := by
  rcases jc_quartets a b c d t with ⟨h1, h2, h3⟩
  rw [h1, h2, h3, max_lt_iff]
  rcases jc_gaps a b c d t with ⟨hg1, hg2⟩
  rcases le_total ((abc a b c d).2.1) ((abc a b c d).2.2) with h | h
  · rw [max_eq_right h]
    have hmul := mul_le_mul_of_nonneg_left h ht
    constructor
    · rintro ⟨hB, hC⟩; linarith
    · intro hA; constructor <;> linarith
  · rw [max_eq_left h]
    have hmul := mul_le_mul_of_nonneg_left h ht
    constructor
    · rintro ⟨hB, hC⟩; linarith
    · intro hA; constructor <;> linarith


theorem jc_boundary_ratio {a b c d t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    t * max ((abc a b c d).2.1) ((abc a b c d).2.2) < (abc a b c d).1 ↔
    t < (abc a b c d).1 / max ((abc a b c d).2.1) ((abc a b c d).2.2) := by
  have hp : 0 < (abc a b c d).2.1 := by dsimp [abc, pairB, prod4]; positivity
  have hmax := hp.trans_le (le_max_left (abc a b c d).2.1 (abc a b c d).2.2)
  rw [lt_div_iff₀ hmax]

/-- The literal filter on the JC site law has exactly the algebraic feasibility boundary. -/
theorem jc_filter_exists {a b c d t : ℝ}
    (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b) (hb1 : b < 1)
    (hc : 0 ≤ c) (hc1 : c < 1) (hd : 0 ≤ d) (hd1 : d < 1)
    (ht : 0 ≤ t) (ht1 : t < 1) :
    (∃ z : ℝ, 0 ≤ z ∧ FilterSuccess
      (quartet12 (jcLaw a b c d t)) (quartet13 (jcLaw a b c d t))
      (quartet14 (jcLaw a b c d t)) (pendantMean (jcLaw a b c d t)) z) ↔
    t * max ((abc a b c d).2.1) ((abc a b c d).2.2) < (abc a b c d).1 := by
  have hp := jc_positive ha ha1 hb hb1 hc hc1 hd hd1 ht ht1
  have hm := mean_pos hp
  have hq : 0 ≤ quartet13 (jcLaw a b c d t) := by
    apply Finset.sum_nonneg
    intro u _
    apply Finset.sum_nonneg
    intro v _
    dsimp
    split_ifs <;> first | exact le_rfl | exact (hp _ _ _ _).le
  rw [cutoff_exists _ _ _ _ hm (hq.trans (le_max_left _ _)), jc_feasibility _ _ _ _ _ ht]

/-- Theorem 4.1: sharp independent error-box certificate. Here s=c/100. -/
theorem robust_corners (T F m δ s : ℝ) (hδ : 0 ≤ δ) (hs : 0 ≤ s) :
    RobustSuccess T F m δ s ↔
      F + δ < s * (m - δ) ∧ s * (m + δ) ≤ T - δ := by
  constructor
  · intro h
    have hT : |(T - δ) - T| ≤ δ := by
      simpa only [show (T - δ) - T = -δ by ring, abs_neg, abs_of_nonneg hδ] using (le_rfl : δ ≤ δ)
    have hF : |(F + δ) - F| ≤ δ := by simp [abs_of_nonneg hδ]
    have hm1 : |(m - δ) - m| ≤ δ := by
      simpa only [show (m - δ) - m = -δ by ring, abs_neg, abs_of_nonneg hδ] using (le_rfl : δ ≤ δ)
    have hm2 : |(m + δ) - m| ≤ δ := by simp [abs_of_nonneg hδ]
    exact ⟨(h _ _ _ hT hF hm1).1, (h _ _ _ hT hF hm2).2⟩
  · rintro ⟨h1, h2⟩ T' F' m' hT hF hm
    rcases abs_le.mp hT with ⟨hT1, hT2⟩
    rcases abs_le.mp hF with ⟨hF1, hF2⟩
    rcases abs_le.mp hm with ⟨hm1, hm2⟩
    have hlo : s * (m - δ) ≤ s * m' := mul_le_mul_of_nonneg_left (by linarith) hs
    have hhi : s * m' ≤ s * (m + δ) := mul_le_mul_of_nonneg_left (by linarith) hs
    constructor <;> linarith

theorem robust_interval (T F m δ s : ℝ) (hδ : 0 ≤ δ) (hs : 0 ≤ s) (hm : δ < m) :
    RobustSuccess T F m δ s ↔
      (F + δ) / (m - δ) < s ∧ s ≤ (T - δ) / (m + δ) := by
  rw [robust_corners T F m δ s hδ hs, div_lt_iff₀ (by linarith : 0 < m - δ),
    le_div_iff₀ (by linarith : 0 < m + δ)]

theorem midpoint_gaps (T F m δ : ℝ) (hm : 0 < m) :
    (optimalScale T F m * (m - δ) - (F + δ)) * (2*m) =
      m*(T-F) - δ*(2*m+T+F) ∧
    ((T - δ) - optimalScale T F m * (m + δ)) * (2*m) =
      m*(T-F) - δ*(2*m+T+F) := by
  constructor <;> unfold optimalScale <;> field_simp [ne_of_gt hm] <;> ring

/-- Theorem 4.2: the single midpoint scale attains every admissible error radius. -/
theorem optimal_radius (T F m δ : ℝ) (hm : 0 < m) (hF : 0 ≤ F)
    (hTF : F < T) (hδ : 0 ≤ δ) :
    (∃ s : ℝ, 0 ≤ s ∧ RobustSuccess T F m δ s) ↔ δ < radius T F m := by
  have hT : 0 < T := lt_of_le_of_lt hF hTF
  have hden : 0 < 2*m + T + F := by linarith
  constructor
  · rintro ⟨s, hs, hh⟩
    rcases (robust_corners T F m δ s hδ hs).mp hh with ⟨h1, h2⟩
    have hmd : 0 < m - δ := by
      by_contra h
      have hz := mul_nonpos_of_nonneg_of_nonpos hs (le_of_not_gt h)
      linarith
    have hmp : 0 < m + δ := by linarith
    have hp1 := mul_lt_mul_of_pos_right h1 hmp
    have hp2 := mul_le_mul_of_nonneg_right h2 hmd.le
    unfold radius
    apply (lt_div_iff₀ hden).mpr
    nlinarith
  · intro h
    have hcross : δ * (2*m + T + F) < m*(T-F) := (lt_div_iff₀ hden).mp h
    have hscale : 0 ≤ optimalScale T F m := by unfold optimalScale; positivity
    refine ⟨optimalScale T F m, hscale, (robust_corners _ _ _ _ _ hδ hscale).mpr ?_⟩
    rcases midpoint_gaps T F m δ hm with ⟨h1, h2⟩
    have hpos : 0 < m*(T-F) - δ*(2*m+T+F) := by linarith
    constructor
    · apply lt_of_sub_pos
      apply (mul_pos_iff_of_pos_right (by linarith : 0 < 2*m)).mp
      rwa [h1]
    · apply le_of_lt
      apply lt_of_sub_pos
      apply (mul_pos_iff_of_pos_right (by linarith : 0 < 2*m)).mp
      rwa [h2]

theorem midpoint_robust (T F m δ : ℝ) (hm : 0 < m) (hF : 0 ≤ F)
    (hTF : F < T) (hδ : 0 ≤ δ) (hδr : δ < radius T F m) :
    RobustSuccess T F m δ (optimalScale T F m) := by
  have hT : 0 < T := lt_of_le_of_lt hF hTF
  have hden : 0 < 2*m + T + F := by linarith
  have hcross : δ * (2*m + T + F) < m*(T-F) := (lt_div_iff₀ hden).mp hδr
  have hs : 0 ≤ optimalScale T F m := by unfold optimalScale; positivity
  rcases midpoint_gaps T F m δ hm with ⟨h1, h2⟩
  have hpos : 0 < m*(T-F) - δ*(2*m+T+F) := by linarith
  apply (robust_corners _ _ _ _ _ hδ hs).mpr
  constructor
  · apply lt_of_sub_pos
    apply (mul_pos_iff_of_pos_right (by linarith : 0 < 2*m)).mp
    rwa [h1]
  · apply le_of_lt
    apply lt_of_sub_pos
    apply (mul_pos_iff_of_pos_right (by linarith : 0 < 2*m)).mp
    rwa [h2]

end ThresholdCalibration
