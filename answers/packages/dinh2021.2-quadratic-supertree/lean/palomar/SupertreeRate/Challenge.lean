import Mathlib

/-!
Definitions for the likelihood and geometry results.
`hellKernel` uses the squared Hellinger convention without a factor of one half.
-/

noncomputable section
open MeasureTheory

namespace SupertreeRate

def klKernel (z : ℝ) : ℝ := Real.exp z - 1 - z

def hellKernel (z : ℝ) : ℝ := (Real.exp (z / 2) - 1) ^ 2

def density (A beta r : ℝ) : ℝ := A * Real.exp (-beta * r)

def logRatio (b beta d0 d1 : ℝ) : ℝ := b - beta * (d1 - d0)

abbrev Chart (d : ℕ) := EuclideanSpace ℝ (Fin d)

def positiveCap {d : ℕ} (a : ℝ) (u : Chart d) : Set (Chart d) :=
  Metric.closedBall ((4 * a) • u) a

def negativeCap {d : ℕ} (a : ℝ) (u : Chart d) : Set (Chart d) :=
  Metric.closedBall ((-4 * a) • u) a

def patch {d : ℕ} (a : ℝ) : Set (Chart d) :=
  Metric.closedBall (0 : Chart d) (6 * a)

def capVolume (d : ℕ) (a : ℝ) : ℝ :=
  (volume : Measure (Chart d)).real (Metric.closedBall 0 a)

def hellIntegral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (p z : Ω → ℝ) : ℝ :=
  ∫ x, p x * hellKernel (z x) ∂μ

def klIntegral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (p z : Ω → ℝ) : ℝ :=
  ∫ x, p x * klKernel (z x) ∂μ

def localCoefficient (d : ℕ) (a A beta : ℝ) : ℝ :=
  capVolume d a * A * Real.exp (-5 * beta * a) * beta ^ 2 / 144

def likelihoodNetBound (N L eta information r : ℝ) : ℝ :=
  N * Real.exp ((L + eta - information * r ^ 2) / 2)

end SupertreeRate

open scoped BigOperators RealInnerProductSpace

namespace SupertreeRateChallenge
open SupertreeRate

/- Geometry: exact source statements. -/
theorem positive_cap_geometry {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u y : E) (a t : ℝ)
    (hu : ‖u‖ = 1) (ha : 0 < a) (ht : 0 ≤ t) (hta : t ≤ a)
    (hy : ‖y - (4 * a) • u‖ ≤ a) :
    ‖y‖ ≤ 5 * a ∧ ‖y - t • u‖ ≤ 6 * a ∧
      t / 3 ≤ ‖y‖ - ‖y - t • u‖ := by
  sorry

theorem negative_cap_geometry {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u y : E) (a t : ℝ)
    (hu : ‖u‖ = 1) (ha : 0 < a) (ht : 0 ≤ t) (hta : t ≤ a)
    (hy : ‖y - (-4 * a) • u‖ ≤ a) :
    ‖y‖ ≤ 5 * a ∧ ‖y - t • u‖ ≤ 6 * a ∧
      t / 3 ≤ ‖y - t • u‖ - ‖y‖ := by
  sorry

theorem cap_volume {d : ℕ} (a : ℝ) (u : Chart d) :
    (volume : Measure (Chart d)).real (positiveCap a u) = capVolume d a ∧
    (volume : Measure (Chart d)).real (negativeCap a u) = capVolume d a := by
  sorry

theorem cap_volume_pos (d : ℕ) (a : ℝ) (ha : 0 < a) :
    0 < capVolume d a := by
  sorry

theorem cap_log_separation {d : ℕ} (a t beta b : ℝ) (u : Chart d)
    (ha : 0 < a) (ht : 0 ≤ t) (hta : t ≤ a) (hbeta : 0 ≤ beta) (hu : ‖u‖ = 1) :
    (∀ y ∈ positiveCap a u,
      beta * t / 3 ≤ logRatio b beta ‖y‖ ‖y - t • u‖) ∨
    (∀ y ∈ negativeCap a u,
      logRatio b beta ‖y‖ ‖y - t • u‖ ≤ -(beta * t / 3)) := by
  sorry

/- Scalar: exact source statements. -/
theorem hell_kernel_separated (z delta : ℝ) (hdelta : 0 ≤ delta) (hdelta1 : delta ≤ 1)
    (hz : delta ≤ z ∨ z ≤ -delta) : delta ^ 2 / 16 ≤ hellKernel z := by
  sorry

theorem hell_kernel_le_kl (z : ℝ) : hellKernel z ≤ klKernel z := by
  sorry

theorem kl_kernel_upper (z B : ℝ) (hB : 0 ≤ B) (hz : |z| ≤ B) :
    klKernel z ≤ B ^ 2 * Real.exp B := by
  sorry

theorem density_log_ratio (A B beta d0 d1 : ℝ) (hA : 0 < A) (hB : 0 < B) :
    Real.log (density A beta d0 / density B beta d1) =
      -logRatio (Real.log B - Real.log A) beta d0 d1 := by
  sorry

theorem density_hellinger_identity (A B beta d0 d1 : ℝ) (hA : 0 < A) (hB : 0 < B) :
    (Real.sqrt (density B beta d1) - Real.sqrt (density A beta d0)) ^ 2 =
      density A beta d0 * hellKernel
        (logRatio (Real.log B - Real.log A) beta d0 d1) := by
  sorry

/- Information: exact source statements. -/
theorem local_coefficient_pos (d : ℕ) (a A beta : ℝ)
    (ha : 0 < a) (hA : 0 < A) (hbeta : 0 < beta) :
    0 < localCoefficient d a A beta := by
  sorry

theorem arbitrary_direction_patch_lower {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (chart : Chart d → Ω) (d0 d1 : Ω → ℝ)
    (a A beta b : ℝ) (h : Chart d)
    (ha : 0 < a) (hh : ‖h‖ ≤ a) (hA : 0 < A) (hbeta : 0 < beta)
    (hsmall : beta * ‖h‖ / 3 ≤ 1) (hc : Measurable chart)
    (hvol : Measure.map chart (volume.restrict (patch a)) ≤ μ)
    (hd0 : ∀ y ∈ patch a, d0 (chart y) = ‖y‖)
    (hd1 : ∀ y ∈ patch a, d1 (chart y) = ‖y - h‖)
    (hFi : Integrable (fun x => density A beta (d0 x) *
      hellKernel (logRatio b beta (d0 x) (d1 x))) μ) :
    localCoefficient d a A beta * ‖h‖ ^ 2 ≤
      hellIntegral μ (fun x => density A beta (d0 x))
        (fun x => logRatio b beta (d0 x) (d1 x)) := by
  sorry

theorem hell_integral_le_kl {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (p z : Ω → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hh : Integrable (fun x => p x * hellKernel (z x)) μ)
    (hk : Integrable (fun x => p x * klKernel (z x)) μ) :
    hellIntegral μ p z ≤ klIntegral μ p z := by
  sorry

theorem normalized_kl_identity {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (p z : Ω → ℝ)
    (hp : Integrable p μ) (hq : Integrable (fun x => p x * Real.exp (z x)) μ)
    (hpz : Integrable (fun x => p x * z x) μ)
    (hpn : ∫ x, p x ∂μ = 1) (hqn : ∫ x, p x * Real.exp (z x) ∂μ = 1) :
    klIntegral μ p z = -(∫ x, p x * z x ∂μ) := by
  sorry

theorem normalized_kl_upper {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (p z : Ω → ℝ) (B : ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hp : Integrable p μ)
    (hk : Integrable (fun x => p x * klKernel (z x)) μ)
    (hpn : ∫ x, p x ∂μ = 1) (hB : 0 ≤ B) (hz : ∀ x, |z x| ≤ B) :
    klIntegral μ p z ≤ B ^ 2 * Real.exp B := by
  sorry

theorem normalizer_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (p q delta : Ω → ℝ) (b beta t : ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hp : Integrable p μ) (hq : Integrable q μ)
    (hpn : ∫ x, p x ∂μ = 1) (hqn : ∫ x, q x ∂μ = 1)
    (hbeta : 0 ≤ beta) (hd : ∀ x, |delta x| ≤ t)
    (hqdef : ∀ x, q x = p x * Real.exp (b - beta * delta x)) :
    |b| ≤ beta * t := by
  sorry

theorem full_log_ratio_bound (b beta t delta : ℝ) (hbeta : 0 ≤ beta)
    (hb : |b| ≤ beta * t) (hd : |delta| ≤ t) :
    |b - beta * delta| ≤ 2 * beta * t := by
  sorry

/- Likelihood: exact source statements. -/
theorem information_from_coverage {I Q : Type*} [Fintype I] [DecidableEq I]
    (cover : Q → Finset I) (H distLocal : I → ℝ)
    (m c kappa r : ℝ) (hm : 0 ≤ m) (hc : 0 ≤ c) (hk : 0 ≤ kappa) (hr : 0 ≤ r)
    (hH : ∀ i, 0 ≤ H i) (hd : ∀ i, 0 ≤ distLocal i)
    (hquad : ∀ i, c * distLocal i ^ 2 ≤ H i)
    (hcover : ∀ q, m ≤ (cover q).card)
    (hsep : ∃ q, ∀ i ∈ cover q, kappa * r ≤ distLocal i) :
    m * c * kappa ^ 2 * r ^ 2 ≤ ∑ i, H i := by
  sorry

theorem half_likelihood_moment_bound {I : Type*} [Fintype I]
    {X : I → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : (i : I) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (z : (i : I) → X i → ℝ)
    (hz : ∀ i, Integrable (fun x => Real.exp (z i x)) (μ i))
    (hh : ∀ i, Integrable (fun x => Real.exp (z i x / 2)) (μ i))
    (hn : ∀ i, ∫ x, Real.exp (z i x) ∂μ i = 1) :
    (∫ x, ∏ i, Real.exp (z i (x i) / 2) ∂Measure.pi μ) ≤
      Real.exp (-(∑ i, ∫ x, hellKernel (z i x) ∂μ i) / 2) := by
  sorry

theorem mle_net_bound {I J Θ : Type*} [Fintype I] [Fintype J] [PseudoMetricSpace Θ]
    {X : I → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : (i : I) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (z : Θ → (i : I) → X i → ℝ) (net : J → Θ) (truth : Θ)
    (estimate : ((i : I) → X i) → Θ)
    (score : ((i : I) → X i) → Θ → ℝ)
    (epsilon r K eta information : ℝ)
    (hK : 0 ≤ K) (hr : 0 ≤ r) (hinfo0 : 0 ≤ information)
    (hnet : ∀ θ, ∃ j, dist θ (net j) ≤ epsilon)
    (hlip : ∀ x θ θ', |score x θ - score x θ'| ≤ K * dist θ θ')
    (hfit : ∀ x, score x truth - eta ≤ score x (estimate x))
    (hscore : ∀ x j, score x (net j) - score x truth = ∑ i, z (net j) i (x i))
    (hz : ∀ j i, Integrable (fun x => Real.exp (z (net j) i x)) (μ i))
    (hh : ∀ j i, Integrable (fun x => Real.exp (z (net j) i x / 2)) (μ i))
    (hn : ∀ j i, ∫ x, Real.exp (z (net j) i x) ∂μ i = 1)
    (hinfo : ∀ j, information * dist (net j) truth ^ 2 ≤
      ∑ i, ∫ x, hellKernel (z (net j) i x) ∂μ i) :
    (Measure.pi μ).real {x | r + epsilon ≤ dist (estimate x) truth} ≤
      (Fintype.card J : ℝ) *
        Real.exp ((K * epsilon + eta - information * r ^ 2) / 2) := by
  sorry

theorem sample_net_substitution (k : ℕ) (L eta information r N : ℝ) (hk : k ≠ 0) :
    N * Real.exp (((k : ℝ) * L * (1 / k) + eta - information * r ^ 2) / 2) =
      likelihoodNetBound N L eta information r := by
  sorry

/- Sharpness: exact source statements. -/
theorem globalize_quadratic (f r radius c farGap diameter : ℝ)
    (hr : 0 ≤ r) (hdiam : r ≤ diameter) (hdiam0 : 0 < diameter)
    (hc : 0 ≤ c) (hgap : 0 ≤ farGap)
    (hnear : r ≤ radius → c * r ^ 2 ≤ f)
    (hfar : radius < r → farGap ≤ f) :
    min c (farGap / diameter ^ 2) * r ^ 2 ≤ f := by
  sorry

theorem two_point_error_one {Ω Θ : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Θ]
    (μ0 μ1 : Measure Ω) [IsProbabilityMeasure μ0] [IsProbabilityMeasure μ1]
    (estimate : Ω → Θ) (theta0 theta1 : Θ) (r tv : ℝ)
    (hsep : 2 * r ≤ dist theta0 theta1)
    (hE : MeasurableSet {x | r ≤ dist (estimate x) theta0})
    (hTV : ∀ E : Set Ω, MeasurableSet E → |μ0.real E - μ1.real E| ≤ tv) :
    (1 - tv) / 2 ≤ μ0.real {x | r ≤ dist (estimate x) theta0} ∨
    (1 - tv) / 2 ≤ μ1.real {x | r ≤ dist (estimate x) theta1} := by
  sorry

theorem active_locus_information {I : Type*} [Fintype I] [DecidableEq I]
    (active : Finset I) (K : I → ℝ) (C h : ℝ)
    (hzero : ∀ i ∉ active, K i = 0)
    (hactive : ∀ i ∈ active, K i ≤ C * h ^ 2) :
    (∑ i, K i) ≤ (active.card : ℝ) * C * h ^ 2 := by
  sorry

theorem square_root_information_budget (m C h : ℝ)
    (hscale : m * h ^ 2 ≤ 1 / (8 * C)) (hC : 0 < C) :
    m * C * h ^ 2 ≤ 1 / 8 := by
  sorry

theorem chain_budget (t : ℝ) (ht : 0 ≤ t) (J : ℕ) :
    ∑ j ∈ Finset.range J, (t + j + 1) / (2 : ℝ)^j ≤ 2*t + 4 := by
  sorry

theorem chain_escape {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : Set Ω) (J : ℕ) (S : ℕ → Ω → ℝ)
    (I : ℕ → Type*) [∀ j, Fintype (I j)] (Z : ∀ j, I j → Ω → ℝ)
    (p : ℕ → ℝ) (B t drift cost : ℝ) (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hstart : ∀ x ∈ A, S 0 x = 0)
    (hend : ∀ x ∈ A, drift ≤ cost + S J x)
    (hedge : ∀ x ∈ A, ∀ j < J, ∃ i : I j, S (j+1) x - S j x = Z j i x)
    (htail : ∀ j < J, ∀ i : I j,
      μ.real {x | B * ((t + j + 1) / (2 : ℝ)^j) < Z j i x} ≤ p j)
    (hgap : cost + B * (2*t + 4) < drift) :
    μ.real A ≤ ∑ j ∈ Finset.range J, (Fintype.card (I j) : ℝ) * p j := by
  sorry

theorem shell_union {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : Set Ω) (E : ℕ → Set Ω) (m : ℕ) (δ : ℝ)
    (hd : 0 ≤ δ) (hc : A ⊆ ⋃ j ∈ Finset.range m, E j)
    (hp : ∀ j < m, μ.real (E j) ≤ δ / 2^(j+1)) :
    μ.real A ≤ δ := by
  sorry

end SupertreeRateChallenge
