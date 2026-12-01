import UnboundedEdges.Concentration

noncomputable section
open scoped BigOperators Topology ENNReal
open MeasureTheory ProbabilityTheory Filter

namespace UnboundedEdges

/-- No convexity, differentiability, or prescribed parameter cap is needed. -/
theorem minimizer_exists {Θ : Type*} [TopologicalSpace Θ]
    (L R : Θ → ℝ) (hL : Continuous L) (hR : Continuous R)
    (hL0 : ∀ θ, 0 ≤ L θ) (hcompact : ∀ b, IsCompact {θ | R θ ≤ b})
    (θ₀ : Θ) {regWeight : ℝ} (hWeight : 0 < regWeight) :
    ∃ θ, approximateMinimizer L R regWeight 0 θ := by
  let b := (L θ₀ + regWeight * R θ₀) / regWeight
  have hbase : θ₀ ∈ {θ | R θ ≤ b} := by
    apply (le_div_iff₀ hWeight).mpr; nlinarith [hL0 θ₀]
  obtain ⟨θ, hθ, hmin⟩ := (hcompact b).exists_isMinOn ⟨θ₀, hbase⟩
    (hL.add (continuous_const.mul hR)).continuousOn
  refine ⟨θ, fun x => ?_⟩
  by_cases hx : R x ≤ b
  · simpa using hmin hx
  · have hθ₀ : L θ + regWeight * R θ ≤ L θ₀ + regWeight * R θ₀ := hmin hbase
    have hb : L θ₀ + regWeight * R θ₀ < regWeight * R x := by
      have := (div_lt_iff₀ hWeight).mp (lt_of_not_ge hx)
      simpa [b, mul_comm] using this
    linarith [hL0 x]

/-- The single deterministic inequality driving localization and consistency. -/
theorem basic_inequality {Θ : Type*} (L Lhat R : Θ → ℝ) (truth fit : Θ)
    {regWeight ε η : ℝ} (hWeight : 0 ≤ regWeight) (hR : ∀ θ, 0 ≤ R θ)
    (herror : ∀ θ, |Lhat θ - L θ| ≤ ε)
    (hfit : approximateMinimizer Lhat R regWeight η fit) :
    L fit - L truth + regWeight * R fit ≤ 2 * ε + η + regWeight * R truth ∧
    L fit - L truth ≤ 2 * ε + η + regWeight * R truth := by
  have h1 := (abs_le.mp (herror fit)).1
  have h2 := (abs_le.mp (herror truth)).2
  have h3 := hfit truth
  have hr := mul_nonneg hWeight (hR fit)
  constructor <;> linarith

theorem penalty_localization {Θ : Type*} (L Lhat R : Θ → ℝ) (truth fit : Θ)
    {regWeight ε η : ℝ} (hWeight : 0 < regWeight) (hR : ∀ θ, 0 ≤ R θ)
    (htruth : ∀ θ, L truth ≤ L θ)
    (herror : ∀ θ, |Lhat θ - L θ| ≤ ε)
    (hfit : approximateMinimizer Lhat R regWeight η fit) :
    R fit ≤ R truth + (2 * ε + η) / regWeight := by
  have h := (basic_inequality L Lhat R truth fit hWeight.le hR herror hfit).1
  have hp := htruth fit
  apply (mul_le_mul_iff_of_pos_right hWeight).mp
  have heq : (R truth + (2 * ε + η) / regWeight) * regWeight = regWeight * R truth + (2 * ε + η) := by
    field_simp [hWeight.ne']
  rw [heq]
  nlinarith

/-- A certificate computed from the observed objective, without concentration. -/
theorem observed_localization {Θ : Type*} (Lhat R : Θ → ℝ) (guide fit : Θ)
    {regWeight η : ℝ} (hWeight : 0 < regWeight) (hL : ∀ θ, 0 ≤ Lhat θ)
    (hfit : approximateMinimizer Lhat R regWeight η fit) :
    R fit ≤ R guide + (Lhat guide + η) / regWeight := by
  have h := hfit guide
  apply (mul_le_mul_iff_of_pos_right hWeight).mp
  have heq : (R guide + (Lhat guide + η) / regWeight) * regWeight = regWeight * R guide + Lhat guide + η := by
    field_simp [hWeight.ne']; ring
  rw [heq]
  nlinarith [hL fit]

theorem observed_radius {Θ : Type*} [MetricSpace Θ] (Lhat : Θ → ℝ) (guide fit : Θ)
    {regWeight η : ℝ} (hWeight : 0 < regWeight) (hL : ∀ θ, 0 ≤ Lhat θ)
    (hfit : approximateMinimizer Lhat (fun θ => dist θ guide ^ 2) regWeight η fit) :
    dist fit guide ≤ Real.sqrt ((Lhat guide + η) / regWeight) := by
  have h := observed_localization Lhat (fun θ => dist θ guide ^ 2) guide fit hWeight hL hfit
  simp only [dist_self, zero_pow (by decide : 2 ≠ 0), zero_add] at h
  exact Real.le_sqrt_of_sq_le h

/-- Observable coordinate caps for a squared radial penalty. The penalty centre
need not be feasible: comparison uses any feasible reference parameter. -/
theorem observed_coordinate_cap {Θ I : Type*}
    (Lhat radius : Θ → ℝ) (coordinate : I → Θ → ℝ) (centre : I → ℝ)
    (reference fit : Θ) {regWeight η : ℝ} (hWeight : 0 < regWeight) (hL : ∀ θ, 0 ≤ Lhat θ)
    (hcoordinate : ∀ i θ, |coordinate i θ - centre i| ≤ radius θ)
    (hfit : approximateMinimizer Lhat (fun θ => radius θ ^ 2) regWeight η fit) :
    ∀ i, coordinate i fit ≤ centre i +
      Real.sqrt (radius reference ^ 2 + (Lhat reference + η) / regWeight) := by
  have h := observed_localization Lhat (fun θ => radius θ ^ 2)
    reference fit hWeight hL hfit
  have hr : radius fit ≤
      Real.sqrt (radius reference ^ 2 + (Lhat reference + η) / regWeight) :=
    Real.le_sqrt_of_sq_le h
  intro i
  have hc := (le_abs_self (coordinate i fit - centre i)).trans (hcoordinate i fit)
  linarith

/-- A continuous uniquely minimized loss is separated from its minimum on each
compact penalty sublevel outside every metric ball. -/
theorem compact_separation {Θ : Type*} [MetricSpace Θ] (L R : Θ → ℝ)
    (hL : Continuous L) (hcompact : ∀ b, IsCompact {θ | R θ ≤ b}) (truth : Θ)
    (hmin : ∀ θ, L truth ≤ L θ) (hunique : ∀ θ, L θ = L truth → θ = truth)
    (b : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ gap, 0 < gap ∧ ∀ θ, R θ ≤ b → r ≤ dist θ truth → gap ≤ L θ - L truth := by
  let K := {θ | R θ ≤ b} ∩ {θ | r ≤ dist θ truth}
  have hk : IsCompact K := (hcompact b).inter_right
    (isClosed_le continuous_const (continuous_id.dist continuous_const))
  obtain ⟨a, ha, hsep⟩ := hk.exists_forall_le' hL.continuousOn (a := L truth) (by
    intro θ hθ
    apply lt_of_le_of_ne (hmin θ)
    intro heq
    have he : θ = truth := hunique θ heq.symm
    have hd := hθ.2
    simp [he] at hd
    linarith)
  refine ⟨a - L truth, sub_pos.mpr ha, ?_⟩
  intro θ hR hd
  have := hsep θ ⟨hR, hd⟩
  linarith

/-- Pathwise consistency of approximate regularized minima. Uniform errors and
optimization tolerances may hold only eventually. The penalty need not be convex. -/
theorem regularized_consistency {Θ : Type*} [MetricSpace Θ]
    (L R : Θ → ℝ) (hL : Continuous L) (hR : ∀ θ, 0 ≤ R θ)
    (hcompact : ∀ b, IsCompact {θ | R θ ≤ b}) (truth : Θ)
    (hmin : ∀ θ, L truth ≤ L θ) (hunique : ∀ θ, L θ = L truth → θ = truth)
    (Lhat : ℕ → Θ → ℝ) (fit : ℕ → Θ) (regWeight ε η : ℕ → ℝ)
    (hWeight : ∀ n, 0 < regWeight n)
    (hWeight0 : Tendsto regWeight atTop (𝓝 0)) (hε0 : Tendsto ε atTop (𝓝 0))
    (hη0 : Tendsto η atTop (𝓝 0))
    (herror : ∀ᶠ n in atTop, ∀ θ, |Lhat n θ - L θ| ≤ ε n)
    (hfit : ∀ᶠ n in atTop, approximateMinimizer (Lhat n) R (regWeight n) (η n) (fit n))
    {B : ℝ} (hschedule : ∀ᶠ n in atTop, 2 * ε n + η n ≤ B * regWeight n) :
    Tendsto fit atTop (𝓝 truth) := by
  have hloc : ∀ᶠ n in atTop, R (fit n) ≤ R truth + B := by
    filter_upwards [herror, hfit, hschedule] with n he hf hs
    have hp := penalty_localization L (Lhat n) R truth (fit n) (hWeight n) hR hmin he hf
    have hb : (2 * ε n + η n) / regWeight n ≤ B := (div_le_iff₀ (hWeight n)).mpr hs
    linarith
  have hupper : ∀ᶠ n in atTop,
      L (fit n) - L truth ≤ 2 * ε n + η n + regWeight n * R truth := by
    filter_upwards [herror, hfit] with n he hf
    exact (basic_inequality L (Lhat n) R truth (fit n) (hWeight n).le hR he hf).2
  have hzero : Tendsto (fun n => 2 * ε n + η n + regWeight n * R truth) atTop (𝓝 0) := by
    convert ((hε0.const_mul 2).add hη0).add (hWeight0.mul_const (R truth)) using 1 <;> norm_num
  apply Metric.tendsto_nhds.mpr
  intro r hr
  obtain ⟨gap, hgap, hsep⟩ := compact_separation L R hL hcompact truth hmin hunique (R truth + B) hr
  have hsmall : ∀ᶠ n in atTop, 2 * ε n + η n + regWeight n * R truth < gap :=
    hzero.eventually_lt_const hgap
  filter_upwards [hloc, hupper, hsmall] with n hn hu hs
  by_contra hn'
  have := hsep (fit n) hn (le_of_not_gt hn')
  linarith

/-- A quantitative inverse bound can be supplied locally, after localization. -/
theorem localized_rate {Θ : Type*} [MetricSpace Θ]
    (L Lhat R : Θ → ℝ) (truth fit : Θ) {regWeight ε η B A : ℝ} {m : ℕ}
    (hWeight : 0 < regWeight) (hR : ∀ θ, 0 ≤ R θ) (hmin : ∀ θ, L truth ≤ L θ)
    (herror : ∀ θ, |Lhat θ - L θ| ≤ ε)
    (hfit : approximateMinimizer Lhat R regWeight η fit)
    (hschedule : 2 * ε + η ≤ B * regWeight) (hA : 0 ≤ A)
    (hinverse : ∀ θ, R θ ≤ R truth + B → dist θ truth ^ m ≤ A * (L θ - L truth)) :
    dist fit truth ^ m ≤ A * (2 * ε + η + regWeight * R truth) := by
  have hp := penalty_localization L Lhat R truth fit hWeight hR hmin herror hfit
  have hb : (2 * ε + η) / regWeight ≤ B := (div_le_iff₀ hWeight).mpr hschedule
  have hi := hinverse fit (by linarith)
  exact hi.trans (mul_le_mul_of_nonneg_left
    (basic_inequality L Lhat R truth fit hWeight.le hR herror hfit).2 hA)

/-- Proper metric spaces supply compact squared-distance sublevels. -/
theorem squared_distance_compact {Θ : Type*} [MetricSpace Θ] [ProperSpace Θ]
    (guide : Θ) (b : ℝ) : IsCompact {θ | dist θ guide ^ 2 ≤ b} := by
  by_cases hb : 0 ≤ b
  · have heq : {θ | dist θ guide ^ 2 ≤ b} = Metric.closedBall guide (Real.sqrt b) := by
      ext θ
      simp only [Set.mem_setOf_eq, Metric.mem_closedBall]
      exact (Real.le_sqrt dist_nonneg hb).symm
    rw [heq]
    exact isCompact_closedBall guide _
  · have heq : {θ : Θ | dist θ guide ^ 2 ≤ b} = ∅ := by
      ext θ; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact not_le.mpr ((lt_of_not_ge hb).trans_le (sq_nonneg _))
    rw [heq]; exact isCompact_empty

/-- Summable finite-sample bounds give an eventual, pathwise uniform bound.
No measurability of an uncountable supremum is assumed: outer measures suffice. -/
theorem ae_uniform_from_tail {Θ Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (L : Θ → ℝ)
    (Lhat : ℕ → Ω → Θ → ℝ) (ε δ : ℕ → ℝ)
    (hδ : ∀ n, 0 ≤ δ n) (hsum : Summable δ)
    (htail : ∀ n, μ.real {ω | ∃ θ, ε n < |Lhat n ω θ - L θ|} ≤ δ n) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ θ, |Lhat n ω θ - L θ| ≤ ε n := by
  let bad : ℕ → Set Ω := fun n => {ω | ∃ θ, ε n < |Lhat n ω θ - L θ|}
  have hmeasure (n : ℕ) : μ (bad n) ≤ ENNReal.ofReal (δ n) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (bad n))]
    exact ENNReal.ofReal_le_ofReal (htail n)
  have hfinite : (∑' n, μ (bad n)) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hmeasure)
    rw [← ENNReal.ofReal_tsum_of_nonneg hδ hsum]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hfinite] with ω hω
  filter_upwards [hω] with n hn
  intro θ
  exact le_of_not_gt (fun h => hn ⟨θ, h⟩)

theorem ae_regularized_consistency {Θ Ω : Type*} [MetricSpace Θ] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (L R : Θ → ℝ) (hL : Continuous L) (hR : ∀ θ, 0 ≤ R θ)
    (hcompact : ∀ b, IsCompact {θ | R θ ≤ b}) (truth : Θ)
    (hmin : ∀ θ, L truth ≤ L θ) (hunique : ∀ θ, L θ = L truth → θ = truth)
    (Lhat : ℕ → Ω → Θ → ℝ) (fit : ℕ → Ω → Θ) (regWeight ε η δ : ℕ → ℝ)
    (hWeight : ∀ n, 0 < regWeight n)
    (hWeight0 : Tendsto regWeight atTop (𝓝 0)) (hε0 : Tendsto ε atTop (𝓝 0))
    (hη0 : Tendsto η atTop (𝓝 0)) (hδ : ∀ n, 0 ≤ δ n) (hsum : Summable δ)
    (htail : ∀ n, μ.real {ω | ∃ θ, ε n < |Lhat n ω θ - L θ|} ≤ δ n)
    (hfit : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      approximateMinimizer (Lhat n ω) R (regWeight n) (η n) (fit n ω))
    {B : ℝ} (hschedule : ∀ᶠ n in atTop, 2 * ε n + η n ≤ B * regWeight n) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => fit n ω) atTop (𝓝 truth) := by
  filter_upwards [ae_uniform_from_tail μ L Lhat ε δ hδ hsum htail, hfit] with ω he hf
  exact regularized_consistency L R hL hR hcompact truth hmin hunique
    (fun n => Lhat n ω) (fun n => fit n ω) regWeight ε η hWeight hWeight0 hε0 hη0 he hf hschedule

end UnboundedEdges
