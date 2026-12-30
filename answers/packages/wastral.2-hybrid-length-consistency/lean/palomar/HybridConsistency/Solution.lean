module

public import HybridConsistency.Main

@[expose] public section

namespace HybridConsistencyChallenge

open HybridConsistency
open MeasureTheory
open scoped BigOperators

theorem three_lineage_laplace (k : ℝ) (hk : 0 < k) :
    threeLap k = 1 / k := by
  exact HybridConsistency.three_lineage_laplace (k := k) (hk := hk)

theorem four_lineage_laplace (k : ℝ) (hk : 0 < k) :
    fourLap k = 3 / (k * (k + 2)) := by
  exact HybridConsistency.four_lineage_laplace (k := k) (hk := hk)

theorem balanced_history_formula (k u v : ℝ) (hk : 0 < k) :
    balancedTrue k u v = signalMass k (u * v) + discordantMass k (u * v) ∧
    balancedAlt k u v = discordantMass k (u * v) := by
  exact HybridConsistency.balanced_history_formula (k := k) (u := u) (v := v) (hk := hk)

theorem caterpillar_history_formula (k u v : ℝ) (hk : 0 < k) :
    caterpillarTrue k u v = signalMass k u + discordantMass k u ∧
    caterpillarAlt k u v = discordantMass k u := by
  exact HybridConsistency.caterpillar_history_formula (k := k) (u := u) (v := v) (hk := hk)

theorem mass_positive (k z : ℝ) (hk : 0 < k) (hz : 0 < z) (hz1 : z ≤ 1) :
    0 < discordantMass k z ∧ 0 ≤ signalMass k z ∧ 0 < totalMass k z := by
  exact HybridConsistency.mass_positive (k := k) (z := z) (hk := hk) (hz := hz) (hz1 := hz1)

theorem normalized_mass_formula (k z g : ℝ) (hZ : totalMass k z ≠ 0) :
    masses k z g = fun i =>
      (g * totalMass k z) * mscMasses (signalMass k z / totalMass k z) i := by
  exact HybridConsistency.normalized_mass_formula (k := k) (z := z) (g := g) (hZ := hZ)

theorem exponential_power_bound (k f : ℝ) (hk : 1 ≤ k) (hf : 0 ≤ f) :
    k * (Real.exp f - 1) ≤ Real.exp (k * f) - 1 := by
  exact HybridConsistency.exponential_power_bound (k := k) (f := f) (hk := hk) (_hf := hf)

theorem tilt_odds_dominates (k f : ℝ) (hk : 1 ≤ k) (hf : 0 ≤ f) :
    3 * (Real.exp f - 1) ≤ tiltOdds k f := by
  exact HybridConsistency.tilt_odds_dominates (k := k) (f := f) (hk := hk) (hf := hf)

theorem tilt_contrast_dominates (k f : ℝ) (hk : 1 ≤ k) (hf : 0 ≤ f) :
    mscContrast f ≤ tiltContrast k f := by
  exact HybridConsistency.tilt_contrast_dominates (k := k) (f := f) (hk := hk) (hf := hf)

theorem tilt_contrast_strict (k f : ℝ) (hk : 1 < k) (hf : 0 < f) :
    mscContrast f < tiltContrast k f := by
  exact HybridConsistency.tilt_contrast_strict (k := k) (f := f) (hk := hk) (hf := hf)

theorem contrast_from_mass (k f : ℝ) (hk : 0 < k) (hf : 0 ≤ f) :
    signalMass k (Real.exp (-(k * f))) /
      totalMass k (Real.exp (-(k * f))) = tiltContrast k f := by
  exact HybridConsistency.contrast_from_mass (k := k) (f := f) (hk := hk) (hf := hf)

theorem channel_is_probability (a : ℝ) (p : Fin 3 → ℝ)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) (j : Fin 3) :
    (∀ i, 0 ≤ channel a p i j ∧ channel a p i j ≤ 1) ∧
    ∑ i, channel a p i j = 1 := by
  exact HybridConsistency.channel_is_probability (a := a) (p := p) (ha := ha) (ha1 := ha1) (hp := hp) (hsum := hsum) (j := j)

theorem calibrated_gap_formula (a theta : ℝ) (p : Fin 3 → ℝ) :
    calibratedScore (mscMasses theta) a p 0 -
      calibratedScore (mscMasses theta) a p 1 =
      channelGap a (p 0) (p 1) theta ∧
    calibratedScore (mscMasses theta) a p 0 -
      calibratedScore (mscMasses theta) a p 2 =
      channelGap a (p 0) (p 2) theta := by
  exact HybridConsistency.calibrated_gap_formula (a := a) (theta := theta) (p := p)

theorem channel_slope_nonnegative (a p q : ℝ) (ha : 0 ≤ a)
    (ha1 : a ≤ 1) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 ≤ channelSlope a p q := by
  exact HybridConsistency.channel_slope_nonnegative (a := a) (p := p) (q := q) (ha := ha) (ha1 := ha1) (hp := hp) (hq := hq)

theorem gap_mono (a p q theta eta : ℝ) (ha : 0 ≤ a)
    (ha1 : a ≤ 1) (hp : 0 ≤ p) (hq : 0 ≤ q) (ht : theta ≤ eta) :
    channelGap a p q theta ≤ channelGap a p q eta := by
  exact HybridConsistency.gap_mono (a := a) (p := p) (q := q) (theta := theta) (eta := eta) (ha := ha) (ha1 := ha1) (hp := hp) (hq := hq) (ht := ht)

theorem hybrid_preserves_support (k f a p q : ℝ)
    (hk : 1 ≤ k) (hf : 0 ≤ f) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hgood : 0 < channelGap a p q (mscContrast f)) :
    0 < channelGap a p q (tiltContrast k f) := by
  exact HybridConsistency.hybrid_preserves_support (k := k) (f := f) (a := a) (p := p) (q := q) (hk := hk) (hf := hf) (ha := ha) (ha1 := ha1) (hp := hp) (hq := hq) (hgood := hgood)

theorem mixture_preserves_support {ι : Type*} [Fintype ι]
    (w a p q : ι → ℝ) (k f : ℝ) (hk : 1 ≤ k) (hf : 0 ≤ f)
    (hw : ∀ h, 0 ≤ w h) (ha : ∀ h, 0 ≤ a h) (ha1 : ∀ h, a h ≤ 1)
    (hp : ∀ h, 0 ≤ p h) (hq : ∀ h, 0 ≤ q h)
    (hgood : 0 < mixtureGap w a p q (mscContrast f)) :
    0 < mixtureGap w a p q (tiltContrast k f) := by
  exact HybridConsistency.mixture_preserves_support (ι := ι) (w := w) (a := a) (p := p) (q := q) (k := k) (f := f) (hk := hk) (hf := hf) (hw := hw) (ha := ha) (ha1 := ha1) (hp := hp) (hq := hq) (hgood := hgood)

theorem rate_mixture_preserves_support {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (w a p q : ι → ℝ) (r Z k : ρ → ℝ) (f : ℝ)
    (hf : 0 ≤ f) (hw : ∀ h, 0 ≤ w h) (ha : ∀ h, 0 ≤ a h)
    (ha1 : ∀ h, a h ≤ 1) (hp : ∀ h, 0 ≤ p h) (hq : ∀ h, 0 ≤ q h)
    (hr : ∀ t, 0 ≤ r t) (hZ : ∀ t, 0 < Z t) (hk : ∀ t, 1 ≤ k t)
    (hrpos : ∃ t, 0 < r t)
    (hgood : 0 < mixtureGap w a p q (mscContrast f)) :
    0 < ∑ t, r t * Z t * mixtureGap w a p q (tiltContrast (k t) f) := by
  exact HybridConsistency.rate_mixture_preserves_support (ι := ι) (ρ := ρ) (w := w) (a := a) (p := p) (q := q) (r := r) (Z := Z) (k := k) (f := f) (hf := hf) (hw := hw) (ha := ha) (ha1 := ha1) (hp := hp) (hq := hq) (hr := hr) (hZ := hZ) (hk := hk) (hrpos := hrpos) (hgood := hgood)

theorem score_scaling (m : Fin 3 → ℝ) (a c : ℝ)
    (p : Fin 3 → ℝ) (i : Fin 3) :
    calibratedScore (fun j => c * m j) a p i =
      c * calibratedScore m a p i := by
  exact HybridConsistency.score_scaling (m := m) (a := a) (c := c) (p := p) (i := i)

theorem mixture_gap_linear {ι : Type*} [Fintype ι]
    (w a p q : ι → ℝ) (theta : ℝ) :
    mixtureGap w a p q theta =
      (∑ h, w h * channelSlope (a h) (p h) (q h)) * theta +
        ∑ h, w h * channelIntercept (a h) (p h) (q h) := by
  exact HybridConsistency.mixture_gap_linear (ι := ι) (w := w) (a := a) (p := p) (q := q) (theta := theta)

theorem hybrid_gap_formula (k f g a : ℝ) (p : Fin 3 → ℝ)
    (hk : 0 < k) (hf : 0 ≤ f) :
    calibratedScore (masses k (Real.exp (-(k * f))) g) a p 0 -
      calibratedScore (masses k (Real.exp (-(k * f))) g) a p 1 =
      (g * totalMass k (Real.exp (-(k * f)))) *
        channelGap a (p 0) (p 1) (tiltContrast k f) := by
  exact HybridConsistency.hybrid_gap_formula (k := k) (f := f) (g := g) (a := a) (p := p) (hk := hk) (hf := hf)

theorem hybrid_gap_formula_second (k f g a : ℝ) (p : Fin 3 → ℝ)
    (hk : 0 < k) (hf : 0 ≤ f) :
    calibratedScore (masses k (Real.exp (-(k * f))) g) a p 0 -
      calibratedScore (masses k (Real.exp (-(k * f))) g) a p 2 =
      (g * totalMass k (Real.exp (-(k * f)))) *
        channelGap a (p 0) (p 2) (tiltContrast k f) := by
  exact HybridConsistency.hybrid_gap_formula_second (k := k) (f := f) (g := g) (a := a) (p := p) (hk := hk) (hf := hf)

theorem actual_hybrid_preserves_support (k f g a : ℝ) (p : Fin 3 → ℝ)
    (hk : 1 ≤ k) (hf : 0 ≤ f) (hg : 0 < g)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hp : ∀ i, 0 ≤ p i)
    (hs1 : calibratedScore (mscMasses (mscContrast f)) a p 1 <
      calibratedScore (mscMasses (mscContrast f)) a p 0)
    (hs2 : calibratedScore (mscMasses (mscContrast f)) a p 2 <
      calibratedScore (mscMasses (mscContrast f)) a p 0) :
    calibratedScore (masses k (Real.exp (-(k * f))) g) a p 1 <
      calibratedScore (masses k (Real.exp (-(k * f))) g) a p 0 ∧
    calibratedScore (masses k (Real.exp (-(k * f))) g) a p 2 <
      calibratedScore (masses k (Real.exp (-(k * f))) g) a p 0 := by
  exact HybridConsistency.actual_hybrid_preserves_support (k := k) (f := f) (g := g) (a := a) (p := p) (hk := hk) (hf := hf) (hg := hg) (ha := ha) (ha1 := ha1) (hp := hp) (hs1 := hs1) (hs2 := hs2)

theorem affine_threshold (C D theta : ℝ) (hC : 0 < C) :
    0 < C * theta + D ↔ -D / C < theta := by
  exact HybridConsistency.affine_threshold (C := C) (D := D) (theta := theta) (hC := hC)

theorem affine_zero_slope (C D theta : ℝ) (hC : C = 0) :
    0 < C * theta + D ↔ 0 < D := by
  exact HybridConsistency.affine_zero_slope (C := C) (D := D) (theta := theta) (hC := hC)

theorem exact_threshold (a p q theta : ℝ) (hC : 0 < channelSlope a p q) :
    0 < channelGap a p q theta ↔
      -channelIntercept a p q / channelSlope a p q < theta := by
  exact HybridConsistency.exact_threshold (a := a) (p := p) (q := q) (theta := theta) (hC := hC)

theorem zero_slope_threshold (a p q theta : ℝ) (hC : channelSlope a p q = 0) :
    0 < channelGap a p q theta ↔ 0 < channelIntercept a p q := by
  exact HybridConsistency.zero_slope_threshold (a := a) (p := p) (q := q) (theta := theta) (hC := hC)

theorem exp_neg_nat_log_two (n : ℕ) :
    Real.exp (-((n : ℝ) * Real.log 2)) = (1 / 2 : ℝ) ^ n := by
  exact HybridConsistency.exp_neg_nat_log_two (n := n)

theorem exact_example_parameters :
    mscContrast (Real.log 2) = 1 / 2 ∧
    Real.exp (-(3 * Real.log 2)) = 1 / 8 ∧
    Real.exp (-(5 * Real.log 2)) = 1 / 32 ∧
    Real.exp (-(Real.log 2)) = 1 / 2 ∧
    Real.exp (-(2 * Real.log 2)) = 1 / 4 := by
  exact HybridConsistency.exact_example_parameters

theorem strict_rescue_example :
    rescueSupport = ![(1 / 6 : ℝ), 5 / 24, 7 / 72] ∧
    rescueHybrid = ![(19 / 1440 : ℝ), 239 / 25920, 89 / 25920] ∧
    rescueSupport 0 < rescueSupport 1 ∧
    rescueHybrid 1 < rescueHybrid 0 ∧ rescueHybrid 2 < rescueHybrid 0 := by
  exact HybridConsistency.strict_rescue_example

theorem correlated_rate_reversal :
    correlatedSupport = ![(4 / 9 : ℝ), 7 / 27, 4 / 27] ∧
    correlatedHybrid = ![(37 / 5600 : ℝ), 5009 / 544320, 1313 / 544320] ∧
    correlatedSupport 1 < correlatedSupport 0 ∧
    correlatedSupport 2 < correlatedSupport 0 ∧
    correlatedHybrid 0 < correlatedHybrid 1 ∧
    correlatedHybrid 2 < correlatedHybrid 1 ∧
    correlatedHybrid 0 - correlatedHybrid 1 = -1009 / 388800 := by
  exact HybridConsistency.correlated_rate_reversal

theorem finite_assignment_optimal {Q : Type*} [Fintype Q]
    (scores : Q → Fin 3 → ℝ) (truth other : Q → Fin 3)
    (hgap : ∀ q i, i ≠ truth q → scores q i < scores q (truth q))
    (hne : other ≠ truth) : totalScore scores other < totalScore scores truth := by
  exact HybridConsistency.finite_assignment_optimal (Q := Q) (scores := scores) (truth := truth) (other := other) (hgap := hgap) (hne := hne)

theorem finite_tree_family_optimal {Q T : Type*} [Fintype Q]
    (quartets : T → Q → Fin 3) (hinj : Function.Injective quartets)
    (scores : Q → Fin 3 → ℝ) (truth other : T)
    (hgap : ∀ q i, i ≠ quartets truth q → scores q i < scores q (quartets truth q))
    (hne : other ≠ truth) :
    totalScore scores (quartets other) < totalScore scores (quartets truth) := by
  exact HybridConsistency.finite_tree_family_optimal (Q := Q) (T := T) (quartets := quartets) (hinj := hinj) (scores := scores) (truth := truth) (other := other) (hgap := hgap) (hne := hne)

theorem margin_stability (s0 s1 e0 e1 margin eps : ℝ)
    (hmargin : margin ≤ s0 - s1) (he0 : |e0 - s0| ≤ eps)
    (he1 : |e1 - s1| ≤ eps) (hsmall : 2 * eps < margin) : e1 < e0 := by
  exact HybridConsistency.margin_stability (s0 := s0) (s1 := s1) (e0 := e0) (e1 := e1) (margin := margin) (eps := eps) (hmargin := hmargin) (he0 := he0) (he1 := he1) (hsmall := hsmall)

theorem conditional_contrast_bounds (f t : ℝ) (hf : 0 < f) :
    0 < conditionalContrast f t ∧ conditionalContrast f t ≤ 1 ∧
      f / (f + 3 / 2) ≤ conditionalContrast f t := by
  exact HybridConsistency.conditional_contrast_bounds (f := f) (t := t) (hf := hf)

theorem conditional_contrast_antitone (f : ℝ) (hf : 0 < f) :
    Antitone (conditionalContrast f) := by
  exact HybridConsistency.conditional_contrast_antitone (f := f) (hf := hf)

theorem short_length_contrast (f t : ℝ) (hf : 0 < f) (ht : t ≤ f) :
    conditionalContrast f t = 1 := by
  exact HybridConsistency.short_length_contrast (f := f) (t := t) (hf := hf) (ht := ht)

theorem density_positive (f t : ℝ) (hf : 0 < f) (ht : 0 < t) :
    0 < densitySignal f t ∧ 0 ≤ densityDiscordant f t ∧ 0 < densityTotal f t := by
  exact HybridConsistency.density_positive (f := f) (t := t) (hf := hf) (ht := ht)

theorem density_normalization (f t : ℝ) (hf : 0 < f) :
    densityMasses f t = fun i => densityTotal f t * mscMasses (conditionalContrast f t) i := by
  exact HybridConsistency.density_normalization (f := f) (t := t) (hf := hf)

theorem density_calibrated_gap (f t a : ℝ) (p : Fin 3 → ℝ) (hf : 0 < f) :
    (calibratedScore (densityMasses f t) a p 0 - calibratedScore (densityMasses f t) a p 1 =
      densityTotal f t * channelGap a (p 0) (p 1) (conditionalContrast f t)) ∧
    (calibratedScore (densityMasses f t) a p 0 - calibratedScore (densityMasses f t) a p 2 =
      densityTotal f t * channelGap a (p 0) (p 2) (conditionalContrast f t)) := by
  exact HybridConsistency.density_calibrated_gap (f := f) (t := t) (a := a) (p := p) (hf := hf)

theorem associated_integral_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (w d : ℝ → ℝ) (hw : Integrable w μ) (hd : Integrable d μ)
    (hwd : Integrable (fun t => w t * d t) μ)
    (horder : ∀ s t, 0 ≤ (w s - w t) * (d s - d t)) :
    (∫ t, w t ∂μ) * (∫ t, d t ∂μ) ≤ ∫ t, w t * d t ∂μ := by
  exact HybridConsistency.associated_integral_bound (μ := μ) (w := w) (d := d) (hw := hw) (hd := hd) (hwd := hwd) (horder := horder)

theorem antitone_integral_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (w d : ℝ → ℝ) (hw : Integrable w μ) (hd : Integrable d μ)
    (hwd : Integrable (fun t => w t * d t) μ)
    (hwmono : Antitone w) (hdmono : Antitone d) :
    (∫ t, w t ∂μ) * (∫ t, d t ∂μ) ≤ ∫ t, w t * d t ∂μ := by
  exact HybridConsistency.antitone_integral_bound (μ := μ) (w := w) (d := d) (hw := hw) (hd := hd) (hwd := hwd) (hwmono := hwmono) (hdmono := hdmono)

theorem antitone_margin_preservation (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (w d : ℝ → ℝ) (hw : Integrable w μ) (hd : Integrable d μ)
    (hwd : Integrable (fun t => w t * d t) μ)
    (hwmono : Antitone w) (hdmono : Antitone d)
    (hZ : 0 < ∫ t, w t ∂μ) (hgood : 0 < ∫ t, d t ∂μ) :
    0 < ∫ t, w t * d t ∂μ := by
  exact HybridConsistency.antitone_margin_preservation (μ := μ) (w := w) (d := d) (hw := hw) (hd := hd) (hwd := hwd) (hwmono := hwmono) (hdmono := hdmono) (hZ := hZ) (hgood := hgood)

theorem monotone_weight_contrast (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : ℝ) (hf : 0 < f) (w : ℝ → ℝ) (hw : Integrable w μ)
    (hh : Integrable (conditionalContrast f) μ)
    (hwh : Integrable (fun t => w t * conditionalContrast f t) μ)
    (hwmono : Antitone w) (hZ : 0 < ∫ t, w t ∂μ) :
    (∫ t, conditionalContrast f t ∂μ) ≤ weightedContrast μ w (conditionalContrast f) := by
  exact HybridConsistency.monotone_weight_contrast (μ := μ) (f := f) (hf := hf) (w := w) (hw := hw) (hh := hh) (hwh := hwh) (hwmono := hwmono) (hZ := hZ)

theorem arbitrary_weight_contrast_floor (μ : Measure ℝ)
    (f : ℝ) (hf : 0 < f) (w : ℝ → ℝ) (hw : Integrable w μ)
    (hwh : Integrable (fun t => w t * conditionalContrast f t) μ)
    (hw0 : ∀ t, 0 ≤ w t) (hZ : 0 < ∫ t, w t ∂μ) :
    f / (f + 3 / 2) ≤ weightedContrast μ w (conditionalContrast f) := by
  exact HybridConsistency.arbitrary_weight_contrast_floor (μ := μ) (f := f) (hf := hf) (w := w) (hw := hw) (hwh := hwh) (hw0 := hw0) (hZ := hZ)

theorem short_cutoff_contrast_one (μ : Measure ℝ) (f : ℝ) (hf : 0 < f)
    (w : ℝ → ℝ) (hZ : (∫ t, w t ∂μ) ≠ 0)
    (hsupport : ∀ t, w t ≠ 0 → t ≤ f) :
    weightedContrast μ w (conditionalContrast f) = 1 := by
  exact HybridConsistency.short_cutoff_contrast_one (μ := μ) (f := f) (hf := hf) (w := w) (hZ := hZ) (hsupport := hsupport)

theorem affine_weighted_integral (μ : Measure ℝ) (w h : ℝ → ℝ)
    (hw : Integrable w μ) (hwh : Integrable (fun t => w t * h t) μ)
    (C D : ℝ) (hZ : (∫ t, w t ∂μ) ≠ 0) :
    (∫ t, w t * (C * h t + D) ∂μ) =
      (∫ t, w t ∂μ) * (C * weightedContrast μ w h + D) := by
  exact HybridConsistency.affine_weighted_integral (μ := μ) (w := w) (h := h) (hw := hw) (hwh := hwh) (C := C) (D := D) (hZ := hZ)

theorem monotone_length_preserves_support (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f a p q : ℝ) (hf : 0 < f) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (w : ℝ → ℝ)
    (hw : Integrable w μ) (hh : Integrable (conditionalContrast f) μ)
    (hwh : Integrable (fun t => w t * conditionalContrast f t) μ)
    (hwmono : Antitone w) (hZ : 0 < ∫ t, w t ∂μ)
    (hmean : (∫ t, conditionalContrast f t ∂μ) = mscContrast f)
    (hgood : 0 < channelGap a p q (mscContrast f)) :
    0 < ∫ t, w t * channelGap a p q (conditionalContrast f t) ∂μ := by
  exact HybridConsistency.monotone_length_preserves_support (μ := μ) (f := f) (a := a) (p := p) (q := q) (hf := hf) (ha := ha) (ha1 := ha1) (hp := hp) (hq := hq) (w := w) (hw := hw) (hh := hh) (hwh := hwh) (hwmono := hwmono) (hZ := hZ) (hmean := hmean) (hgood := hgood)

theorem estimated_length_kernel_antitone {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (length : ℝ → Ω → ℝ)
    (hmono : ∀ z, Monotone (fun t => length t z))
    (hint : ∀ t, Integrable (fun z => Real.exp (-length t z)) ν) :
    Antitone (fun t => ∫ z, Real.exp (-length t z) ∂ν) := by
  exact HybridConsistency.estimated_length_kernel_antitone (Ω := Ω) (ν := ν) (length := length) (hmono := hmono) (hint := hint)

theorem threshold_quality_realizes (tau : ℝ) (ht0 : 0 < tau) (ht1 : tau < 1) :
    1 / 2 < thresholdQuality tau ∧ thresholdQuality tau < 1 ∧
    0 < channelSlope (thresholdQuality tau) 0 1 ∧
    channelGap (thresholdQuality tau) 0 1 tau = 0 := by
  exact HybridConsistency.threshold_quality_realizes (tau := tau) (ht0 := ht0) (ht1 := ht1)

theorem lower_contrast_reset_reversal (theta eta : ℝ)
    (he0 : 0 ≤ eta) (het : eta < theta) (ht1 : theta < 1) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ 0 < channelGap a 0 1 theta ∧
      0 < channelGap a 0 0 theta ∧ channelGap a 0 1 eta < 0 := by
  exact HybridConsistency.lower_contrast_reset_reversal (theta := theta) (eta := eta) (he0 := he0) (het := het) (ht1 := ht1)

theorem reset_preservation_iff (theta eta : ℝ) (ht0 : 0 < theta)
    (ht1 : theta < 1) (he0 : 0 ≤ eta) :
    ResetPreservation theta eta ↔ theta ≤ eta := by
  exact HybridConsistency.reset_preservation_iff (theta := theta) (eta := eta) (_ht0 := ht0) (ht1 := ht1) (he0 := he0)

theorem general_contrast_mixture_preservation {ι : Type*} [Fintype ι]
    (w a p q : ι → ℝ) (theta eta : ℝ) (ht : theta ≤ eta)
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hgood : 0 < mixtureGap w a p q theta) :
    0 < mixtureGap w a p q eta := by
  exact HybridConsistency.general_contrast_mixture_preservation (ι := ι) (w := w) (a := a) (p := p) (q := q) (theta := theta) (eta := eta) (ht := ht) (hw := hw) (ha := ha) (ha1 := ha1) (hp := hp) (hq := hq) (hgood := hgood)


open MeasureTheory ProbabilityTheory Filter Topology
theorem balanced_path_order (L x y u v a b : ℝ) (A B R : ℝ → ℝ)
    (hA : Monotone A) (hB : Monotone B) (hR : Monotone R)
    (ha : a ≤ x) (hb : b ≤ y) (hu : 0 ≤ u) (hr : 0 ≤ R 0) :
    L + 2*A a + 2*B b + 2*R v ≤
      L + 2*A x + 2*B y + 2*R u + 2*R (u+v) := by
  exact HybridConsistency.balanced_path_order L x y u v a b A B R hA hB hR ha hb hu hr

theorem caterpillar_path_order (L x a t v : ℝ) (A B R : ℝ → ℝ)
    (hA : Monotone A) (hB : Monotone B) (ha : a ≤ x)
    (ht : 0 ≤ t) (hb : 0 ≤ B 0) :
    L + 2*A a + 2*R v ≤ L + 2*A x + 2*B t + 2*R v := by
  exact HybridConsistency.caterpillar_path_order L x a t v A B R hA hB ha ht hb

theorem ordered_weight_means {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s b : Ω → ℝ) (w : Ω → ℝ → ℝ)
    (hs : Integrable (fun x => w x (s x)) μ) (hb : Integrable (fun x => w x (b x)) μ)
    (hw : ∀ᵐ x ∂μ, Antitone (w x)) (hl : ∀ᵐ x ∂μ, s x ≤ b x) :
    (∫ x, w x (b x) ∂μ) ≤ ∫ x, w x (s x) ∂μ := by
  exact HybridConsistency.ordered_weight_means μ s b w hs hb hw hl

theorem coupled_contrast (θ S B : ℝ) (hp : 0 < θ) (hu : θ ≤ 1)
    (hb : 0 < B) (hs : B ≤ S) :
    let z := θ*S + (1-θ)*B
    0 < z ∧ θ ≤ θ*S/z ∧ θ*S/z ≤ 1 ∧
    (fun i : Fin 3 => θ*S*mscMasses 1 i + (1-θ)*B*mscMasses 0 i) =
      (fun i => z * mscMasses (θ*S/z) i) := by
  exact HybridConsistency.coupled_contrast θ S B hp hu hb hs

theorem general_channel_margin {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a p q : Ω → ℝ) (θ η Z : ℝ)
    (hlo : θ ≤ η) (hz : 0 < Z)
    (hc : ∀ᵐ x ∂μ, 0 ≤ a x ∧ a x ≤ 1 ∧ 0 ≤ p x ∧ 0 ≤ q x)
    (hi : Integrable (fun x => channelGap (a x) (p x) (q x) θ) μ)
    (hj : Integrable (fun x => channelGap (a x) (p x) (q x) η) μ) :
    Z * (∫ x, channelGap (a x) (p x) (q x) θ ∂μ) ≤
      ∫ x, Z * channelGap (a x) (p x) (q x) η ∂μ := by
  exact HybridConsistency.general_channel_margin μ a p q θ η Z hlo hz hc hi hj

theorem robust_observation_gap (u v x y c d ε : ℝ)
    (hclean : d ≤ u - v) (hprob : 0 ≤ ε)
    (hfaith : 0 ≤ c) (hbad : -1 ≤ x-y)
    (hsmall : ε < c*d) :
    c*v + ε*y < c*u + ε*x := by
  exact HybridConsistency.robust_observation_gap u v x y c d ε hclean hprob hfaith hbad hsmall

theorem exchangeable_reset (u v b c r : ℝ) (hc : 0 < c) (h : v < u) :
    c*v + r*b < c*u + r*b := by
  exact HybridConsistency.exchangeable_reset u v b c r hc h

theorem coordinate_strong_law {Ω Q T : Type*} [MeasurableSpace Ω] [Fintype Q]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Q → Fin 3 → ℕ → Ω → ℝ)
    (quartets : T → Q → Fin 3) (hinj : Function.Injective quartets) (tree : T)
    (hint : ∀ q i, Integrable (X q i 0) μ)
    (hind : ∀ q i, Pairwise (Function.onFun (fun a b => IndepFun a b μ) (X q i)))
    (hid : ∀ q i n, IdentDistrib (X q i n) (X q i 0) μ μ)
    (hgap : ∀ q i, i ≠ quartets tree q →
      (∫ ω, X q i 0 ω ∂μ) < ∫ ω, X q (quartets tree q) 0 ω ∂μ) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ∀ t : T, t ≠ tree →
      totalScore (fun q i => (∑ l ∈ Finset.range n, X q i l ω) / n) (quartets t) <
      totalScore (fun q i => (∑ l ∈ Finset.range n, X q i l ω) / n) (quartets tree) := by
  exact HybridConsistency.coordinate_strong_law μ X quartets hinj tree hint hind hid hgap

theorem rate_calibration (f : ℝ) (hf : 0 < f) (hu : f ≤ 1/16) :
    let r := 1 + f / (2*(1-f))
    1 ≤ r ∧ (1-f)*r + f*(1/2) = 1 ∧
    (1-f)*(r-1)^2 + f*(1/2-1)^2 = f/(4*(1-f)) ∧
    f/(4*(1-f)) < f/2 ∧
    0 < (1-f)*mscContrast f - 4*f/9 := by
  exact HybridConsistency.rate_calibration f hf hu

theorem weighted_rate_reversal (f r : ℝ) (hf : 0 < f) (hu : f ≤ 1/16) (hr : 1 ≤ r) :
    (1-f) * (Real.exp (-4*r) * signalMass (1+2*r) (Real.exp (-(1+2*r)*f))) <
    f * (4/9 * Real.exp (-2) * totalMass 2 (Real.exp (-2*f))) := by
  exact HybridConsistency.weighted_rate_reversal f r hf hu hr

theorem rate_gap_formulas (f θ k z g u v : ℝ) :
    let m := masses k z g
    let b := masses 2 u v
    let P := fun i => (1-f) * calibratedScore (mscMasses θ) 1 biasVector i +
      f * calibratedScore (mscMasses θ) 0 biasVector i
    let H := fun i => (1-f) * calibratedScore m 1 biasVector i +
      f * calibratedScore b 0 biasVector i
    P 0 - P 1 = (1-f)*θ - 4*f/9 ∧
    P 0 - P 2 = (1-f)*θ - f/9 ∧
    H 0 - H 1 = (1-f)*(g * signalMass k z) - f*(4/9*v*totalMass 2 u) ∧
    H 1 - H 2 = f*(1/3*v*totalMass 2 u) ∧
    (1/9)*θ*(3+2*1)*((1-f)^2+f*(1-f)) +
      (2/9)*(3-1)*θ*(1-f) - (4/9)*(1-(1-f))*1 = P 0 - P 1 := by
  exact HybridConsistency.rate_gap_formulas f θ k z g u v

theorem variable_rate_margin {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a p q : Ω → ℝ) (θ S B : ℝ)
    (hp : 0 < θ) (hu : θ ≤ 1) (hb : 0 < B) (hs : B ≤ S)
    (hc : ∀ᵐ x ∂μ, 0 ≤ a x ∧ a x ≤ 1 ∧ 0 ≤ p x ∧ 0 ≤ q x)
    (hi : ∀ η ∈ Set.Icc θ 1, Integrable (fun x => channelGap (a x) (p x) (q x) η) μ)
    (hgood : 0 < ∫ x, channelGap (a x) (p x) (q x) θ ∂μ) :
    let z := θ*S + (1-θ)*B
    0 < ∫ x, z * channelGap (a x) (p x) (q x) (θ*S/z) ∂μ := by
  exact HybridConsistency.variable_rate_margin μ a p q θ S B hp hu hb hs hc hi hgood

theorem coherent_observation_gap {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a b : Ω → ℝ) (swap : Ω ≃ᵐ Ω)
    (hs : MeasurePreserving swap μ μ)
    (hi : ∀ᵐ x ∂μ, b x = a (swap x))
    (c r ε θ S B x y : ℝ) (hc : 0 ≤ c) (he : 0 ≤ ε)
    (hb : -1 ≤ x-y) (hd : ε < c*(θ*S)) :
    c*((1-θ)*B/3) + r*(∫ t, b t ∂μ) + ε*y <
      c*(θ*S + (1-θ)*B/3) + r*(∫ t, a t ∂μ) + ε*x := by
  exact HybridConsistency.coherent_observation_gap μ a b swap hs hi c r ε θ S B x y hc he hb hd

theorem balanced_double_order (L x y u v a b : ℝ) (A B R : ℝ → ℝ)
    (hA : Monotone A) (hB : Monotone B) (hR : Monotone R)
    (ha : a ≤ x) (hb : b ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : 0 ≤ R 0) :
    L + 2*A a + 2*B b ≤ L + 2*A x + 2*B y + 2*R u + 2*R (u+v) := by
  exact HybridConsistency.balanced_double_order L x y u v a b A B R hA hB hR ha hb hu hv hr

end HybridConsistencyChallenge
