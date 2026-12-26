import CastlesBias.Estimator

namespace CastlesBias
open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
noncomputable section

theorem terminal_weights_positive {p : Parameters} (hp : Valid p) :
    0 < x p - q p / 3 ∧ 0 < y p - q p / 3 := by
  have hx := survival_bounds hp.1
  have hy := survival_bounds hp.2.1
  have hqx : q p < x p := by
    have h := mul_lt_mul_of_pos_left hy.2 hx.1
    simpa [q, x, y] using h
  have hqy : q p < y p := by
    have h := mul_lt_mul_of_pos_right hx.2 hy.1
    simpa [q, x, y] using h
  have hxp : 0 < x p := hx.1
  have hyp : 0 < y p := hy.1
  constructor <;> linarith

theorem correctness_forces_equal_rates {p : Parameters} (hp : Valid p)
    (hI : populationInternal p = trueInternal p)
    (hL : leftBias p = 0) (hR : rightBias p = 0) :
    p.a = p.c ∧ p.b = p.c := by
  let k := trueInternal p / depth p
  have hs := hp.1
  have ht := hp.2.1
  have hx : 0 < 1 - x p := sub_pos.mpr (survival_bounds hs).2
  have hy : 0 < 1 - y p := sub_pos.mpr (survival_bounds ht).2
  have hw := terminal_weights_positive hp
  have hd : depth p ≠ 0 := ne_of_gt (depth_pos hp)
  have hweighted : p.s * (p.a - k) + p.t * (p.b - k) = 0 := by
    have hden : p.s + p.t ≠ 0 := hd
    dsimp [k, depth, trueInternal]
    field_simp [hden]
    ring
  have hl : (p.a - k) * (1 - x p) + (p.c - k) * (x p - q p / 3) = 0 := by
    have he : leftBias p =
        (p.a - k) * (1 - x p) + (p.c - k) * (x p - q p / 3) := by
      rw [leftBias, hI]
      dsimp [k]
      ring
    rwa [← he]
  have hr : (p.b - k) * (1 - y p) + (p.c - k) * (y p - q p / 3) = 0 := by
    have he : rightBias p =
        (p.b - k) * (1 - y p) + (p.c - k) * (y p - q p / 3) := by
      rw [rightBias, hI]
      dsimp [k]
      ring
    rwa [← he]
  have hcoef : 0 < p.s * (x p - q p / 3) * (1 - y p) +
      p.t * (y p - q p / 3) * (1 - x p) :=
    add_pos (mul_pos (mul_pos hs hw.1) hy) (mul_pos (mul_pos ht hw.2) hx)
  have hprod : (p.c - k) * (p.s * (x p - q p / 3) * (1 - y p) +
      p.t * (y p - q p / 3) * (1 - x p)) = 0 := by
    linear_combination p.s * (1 - y p) * hl + p.t * (1 - x p) * hr -
      (1 - x p) * (1 - y p) * hweighted
  have hck : p.c - k = 0 := (mul_eq_zero.mp hprod).resolve_right (ne_of_gt hcoef)
  rw [hck, zero_mul, add_zero] at hl hr
  have hak : p.a - k = 0 := (mul_eq_zero.mp hl).resolve_right (ne_of_gt hx)
  have hbk : p.b - k = 0 := (mul_eq_zero.mp hr).resolve_right (ne_of_gt hy)
  constructor <;> linarith

theorem homogeneous_bias_formula {p : Parameters} (ha : p.a = p.c) (hb : p.b = p.c) :
    biasPolynomial p = p.c ^ 2 * (2 * depth p + 1) * (q p * (depth p + 1) - 1) := by
  dsimp [biasPolynomial, U, trueInternal, D, H, depth, q, x, y]
  rw [ha, hb]
  ring

theorem homogeneous_underestimation {p : Parameters} (hp : Valid p)
    (ha : p.a = p.c) (hb : p.b = p.c) :
    populationInternal p < trueInternal p := by
  apply (internal_bias_classification hp).2.2.mpr
  rw [homogeneous_bias_formula ha hb]
  have hd := depth_pos hp
  have hq : q p * (depth p + 1) < 1 := by
    have h := survival_tangent hd
    have he : survival (depth p) = q p := (q_exp p).symm
    rw [he] at h
    nlinarith
  have hc := hp.2.2.2.2.1
  exact mul_neg_of_pos_of_neg (mul_pos (sq_pos_of_pos hc) (by linarith)) (by linarith)

theorem no_correct_population_vector {p : Parameters} (hp : Valid p) :
    populationLengths p ≠ trueLengths p := by
  intro he
  have hi : populationInternal p = trueInternal p := congrFun he .inner
  have hl : leftBias p = 0 := by
    have h := congrFun he .a
    change p.la + leftBias p = p.la at h
    linarith
  have hr : rightBias p = 0 := by
    have h := congrFun he .c
    change p.lc + rightBias p = p.lc at h
    linarith
  rcases correctness_forces_equal_rates hp hi hl hr with ⟨ha, hb⟩
  exact (ne_of_lt (homogeneous_underestimation hp ha hb)) hi

theorem internally_correct_has_terminal_error {p : Parameters} (hp : Valid p)
    (hI : populationInternal p = trueInternal p) : leftBias p ≠ 0 ∨ rightBias p ≠ 0 := by
  by_cases hl : leftBias p = 0
  · right
    intro hr
    rcases correctness_forces_equal_rates hp hI hl hr with ⟨ha, hb⟩
    exact (ne_of_lt (homogeneous_underestimation hp ha hb)) hI
  · exact Or.inl hl

theorem no_correct_clipped_vector {p : Parameters} (hp : Valid p) (floor : ℝ)
    (hfloor : ∀ e, e ≠ Edge.inner → floor < trueLengths p e) :
    clipTips floor (populationLengths p) ≠ trueLengths p := by
  intro he
  apply no_correct_population_vector hp
  funext e
  have hc := congrFun he e
  by_cases hei : e = Edge.inner
  · simpa [clipTips, hei] using hc
  · simp only [clipTips, if_neg hei] at hc
    have hraw : floor < populationLengths p e := by
      by_contra h
      have hz : populationLengths p e ≤ floor := le_of_not_gt h
      rw [max_eq_left hz] at hc
      exact (ne_of_lt (hfloor e hei)) hc
    rwa [max_eq_right (le_of_lt hraw)] at hc

/-- A wrong almost-sure limit excludes ordinary convergence in probability as well. -/
theorem wrong_ae_limit_not_in_probability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : ℕ → Ω → Edge → ℝ) (v target : Edge → ℝ) (hne : v ≠ target)
    (hae : ∀ᵐ ω ∂μ, Tendsto (fun n => E n ω) atTop (𝓝 v)) :
    ¬ TendstoInMeasure μ E atTop (fun _ => target) := by
  intro hc
  obtain ⟨ns, hns, hsub⟩ := hc.exists_seq_tendsto_ae
  have heq : ∀ᵐ ω ∂μ, v = target := by
    filter_upwards [hae, hsub] with ω hv ht
    exact tendsto_nhds_unique (hv.comp hns.tendsto_atTop) ht
  obtain ⟨ω, hω⟩ := heq.exists
  exact hne hω

end
end CastlesBias
