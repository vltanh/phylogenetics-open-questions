import SaturationPriors.Defs

open Filter Set MeasureTheory
open scoped BigOperators Topology Real Classical

namespace SaturationPriors

theorem product_affinity {Ω : Type*} [Fintype Ω] (p q : Ω → ℝ)
    (hp : IsLaw p) (hq : IsLaw q) (n : ℕ) :
    affinity (iidLaw p n) (iidLaw q n) = (1 - distance p q ^ 2 / 2) ^ n := by
  sorry

theorem calibrated_tail (d : ℝ → ℝ) (t₀ w b : ℝ)
    (hb : 0 < b) (hw : 0 < w) (hw₁ : w < 1)
    (hpos : ∀ t ≥ t₀, 0 < d t)
    (hd : ContDiffOn ℝ 1 d (Ici t₀))
    (hdec : StrictAntiOn d (Ici t₀)) (hlim : Tendsto d atTop (𝓝 0))
    (t : ℝ) (ht : t₀ ≤ t) :
    IntegrableOn (tailDensity d t₀ w b) (Ioi t) ∧
      (∫ x in Ioi t, tailDensity d t₀ w b x) = tailMass d t₀ w b t := by
  sorry

theorem finite_pattern_expansion {Ω : Type*} [Fintype Ω] (p : ℝ → Ω → ℝ)
    (q : Ω → ℝ) (active : Finset Ω) (a r : Ω → ℝ) (k : ℝ)
    (hq : IsLaw q) (hp : ∀ᶠ u in nearZero, IsLaw (p u))
    (hdiff : ∀ i, ∀ᶠ u in nearZero, DifferentiableAt ℝ (fun v => p v i) u)
    (hactive : ∀ i ∈ active, 0 < r i ∧ a i ≠ 0 ∧
      asymptoticRatio nearZero (fun u => p u i - q i) (fun u => a i * u ^ r i) ∧
      asymptoticRatio nearZero (fun u => deriv (fun v => p v i) u)
        (fun u => r i * a i * u ^ (r i - 1)))
    (hinactive : ∀ i ∉ active, ∀ᶠ u in nearZero, p u i = q i)
    (hk : HasExponent active q r k) :
    let C := ∑ i ∈ active.filter (fun i => leadingExponent (q i) (r i) = k),
      leadingCoefficient (q i) (a i)
    0 < C ∧
      asymptoticRatio nearZero (fun u => distance (p u) q)
        (fun u => Real.sqrt C * u ^ (k / 2)) ∧
      asymptoticRatio nearZero (fun u => deriv (fun v => distance (p v) q) u)
        (fun u => Real.sqrt C * (k / 2) * u ^ (k / 2 - 1)) := by
  classical
  sorry

theorem power_calibrated_density (d : ℝ → ℝ) (s t₀ w b : ℝ)
    (hs : 0 < s) (hw : 0 < w) (hb : 0 < b) (h₀ : 0 < d t₀)
    (hd : powerDistance d s) :
    ∃ C > 0, asymptoticRatio atTop (tailDensity d t₀ w b)
      (fun t => C * t ^ (-1 - b * s)) := by
  sorry

theorem exponential_calibrated_density (d : ℝ → ℝ) («λ» t₀ w b : ℝ)
    (hRate : 0 < «λ») (hw : 0 < w) (hb : 0 < b) (h₀ : 0 < d t₀)
    (hd : expDistance d «λ») :
    ∃ C > 0, asymptoticRatio atTop (tailDensity d t₀ w b)
      (fun t => C * Real.exp (-b * «λ» * t)) := by
  sorry

theorem likelihood_power {Ω : Type*} [Fintype Ω] (p : ℝ → Ω → ℝ)
    (q a r : Ω → ℝ) (counts : Ω → ℕ)
    (hq : IsLaw q)
    (hpos : ∀ i, q i > 0 → Tendsto (fun t => p t i) atTop (𝓝 (q i)))
    (hzero : ∀ i, q i = 0 → counts i > 0 → 0 < a i ∧ 0 < r i ∧
      asymptoticRatio atTop (fun t => p t i) (fun t => a i * t ^ (-r i))) :
    let M : ℝ := ∑ i, if q i = 0 then (counts i : ℝ) * r i else 0
    ∃ C > 0, asymptoticRatio atTop (fun t => assignmentLikelihood (p t) counts)
      (fun t => C * t ^ (-M)) := by
  classical
  sorry

theorem posterior_moment_threshold (L prior : ℝ → ℝ) (M s b C D j : ℝ)
    (hC : 0 < C) (hD : 0 < D) (hM : 0 ≤ M) (hs : 0 < s) (hb : 0 < b)
    (hj : 0 < j) (hmL : Measurable L) (hmP : Measurable prior)
    (hL : asymptoticRatio atTop L (fun t => C * t ^ (-M)))
    (hP : asymptoticRatio atTop prior (fun t => D * t ^ (-1 - b * s))) :
    (∃ c > 0, IntegrableOn (fun t => t ^ j * L t * prior t) (Ioi c)) ↔
      j < M + b * s := by
  sorry

theorem constant_rate_branch {a v l : ℕ} (T : RootedTree v l)
    (Q : ReversibleQ a) (len : Fin v → ℝ) (e : Fin v) («λ» : ℝ)
    (he : T.LeavesOnBothSides e) (hpositive : ∀ i ≠ T.root, 0 < len i)
    (hgap : IsSpectralGap Q «λ») :
    expDistance (fun t =>
      distance (treeLaw T Q.pi Q.Q (Function.update len e t) 1) (cutLaw T Q len e 1)) «λ» := by
  sorry

theorem gamma_rate_branch {a v l : ℕ} (T : RootedTree v l)
    (Q : ReversibleQ a) (len : Fin v → ℝ) (e : Fin v) (α : ℝ)
    (he : T.LeavesOnBothSides e) (hpositive : ∀ i ≠ T.root, 0 < len i)
    (ha : 2 ≤ a) (hα : 0 < α) :
    powerDistance (fun t =>
      distance (gammaMixture (treeLaw T Q.pi Q.Q (Function.update len e t)) α)
        (gammaMixture (cutLaw T Q len e) α)) α := by
  sorry

theorem gamma_shape_saturation {a v l : ℕ} (T : RootedTree v l)
    (Q : ReversibleQ a) (len : Fin v → ℝ)
    (hpositive : ∀ i ≠ T.root, 0 < len i) (ha : 2 ≤ a) (hl : 2 ≤ l) :
    powerDistance (fun α =>
      distance (gammaMixture (treeLaw T Q.pi Q.Q len) α) (treeLaw T Q.pi Q.Q len 1)) 1 := by
  sorry

theorem k80_ratio_saturation {v l m : ℕ} (T : RootedTree v l)
    (len : Fin v → ℝ) (R : FiniteRates m)
    (hpositive : ∀ i ≠ T.root, 0 < len i) (hl : 2 ≤ l) :
    powerDistance (fun κ =>
      distance (finiteMixture R (treeLaw T uniformFour (k80AtGauge κ⁻¹) len))
        (finiteMixture R (treeLaw T uniformFour (k80AtGauge 0) len))) (1 / 2) := by
  sorry

theorem gtr_ratio_saturation {v l m : ℕ} (T : RootedTree v l)
    (len : Fin v → ℝ) (R : FiniteRates m) (pi : Fin 4 → ℝ)
    (s : Fin 4 → Fin 4 → ℝ) (a b : Fin 4)
    (hpositive : ∀ i ≠ T.root, 0 < len i) (hl : 2 ≤ l)
    (hpi : IsLaw pi) (hpospi : ∀ i, 0 < pi i) (hab : a ≠ b)
    (hs : ∀ i j, s i j = s j i) (hpos : ∀ i j, i ≠ j → 0 < s i j) :
    powerDistance (fun r =>
      distance (finiteMixture R (treeLaw T pi (gtrAtGauge pi s a b r⁻¹) len))
        (finiteMixture R (treeLaw T pi (gtrAtGauge pi s a b 0) len))) (1 / 2) := by
  sorry

end SaturationPriors
