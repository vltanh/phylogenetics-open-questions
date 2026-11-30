module

public import HybridConsistency.Main

@[expose] public section

namespace HybridConsistencyChallenge

open HybridConsistency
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
  exact HybridConsistency.exponential_power_bound (k := k) (f := f) (hk := hk) (hf := hf)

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

end HybridConsistencyChallenge
