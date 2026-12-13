import SupertreeRate.Geometry
import SupertreeRate.Scalar

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace SupertreeRate

theorem local_coefficient_pos (d : ℕ) (a A beta : ℝ)
    (ha : 0 < a) (hA : 0 < A) (hbeta : 0 < beta) :
    0 < localCoefficient d a A beta := by
  have hv := cap_volume_pos d a ha
  dsimp [localCoefficient]
  positivity

/-- A coordinate chart is used only through its measurable volume embedding.
    The hypothesis says that orthant volume is included in observation volume;
    it does not assume any information or cap-separation conclusion. -/
theorem chart_cap_integral_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (chart : Chart d → Ω) (a : ℝ) (s : Set (Chart d))
    (F : Ω → ℝ) (hc : Measurable chart)
    (hvol : Measure.map chart (volume.restrict (patch a)) ≤ μ)
    (hs : s ⊆ patch a) (hF : ∀ x, 0 ≤ F x) (hFi : Integrable F μ) :
    ∫ y in s, F (chart y) ≤ ∫ x, F x ∂μ := by
  have hmap := hFi.mono_measure hvol
  have hcomp := hmap.comp_measurable hc
  have hlocal : ∫ y in s, F (chart y) ≤ ∫ y in patch a, F (chart y) :=
    setIntegral_mono_set hcomp (Filter.Eventually.of_forall (fun y => hF (chart y)))
      (Filter.Eventually.of_forall (fun y hy => hs hy))
  have hm := integral_mono_measure hvol (Filter.Eventually.of_forall hF) hFi
  rw [integral_map hc.aemeasurable hmap.aestronglyMeasurable] at hm
  exact hlocal.trans hm

/-- The central geometric result. The normalizing log-ratio `b` is arbitrary.
    Positive-volume caps, their geometry and the density lower bound are proved,
    not supplied as statistical hypotheses. -/
theorem euclidean_patch_information_lower {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (chart : Chart d → Ω) (d0 d1 : Ω → ℝ)
    (a t A beta b : ℝ) (u : Chart d)
    (ha : 0 < a) (ht : 0 ≤ t) (hta : t ≤ a) (hA : 0 < A) (hbeta : 0 < beta)
    (hsmall : beta * t / 3 ≤ 1) (hu : ‖u‖ = 1)
    (hc : Measurable chart)
    (hvol : Measure.map chart (volume.restrict (patch a)) ≤ μ)
    (hd0 : ∀ y ∈ patch a, d0 (chart y) = ‖y‖)
    (hd1 : ∀ y ∈ patch a, d1 (chart y) = ‖y - t • u‖)
    (hFi : Integrable (fun x => density A beta (d0 x) *
      hellKernel (logRatio b beta (d0 x) (d1 x))) μ) :
    localCoefficient d a A beta * t ^ 2 ≤
      hellIntegral μ (fun x => density A beta (d0 x))
        (fun x => logRatio b beta (d0 x) (d1 x)) := by
  let F : Ω → ℝ := fun x => density A beta (d0 x) *
    hellKernel (logRatio b beta (d0 x) (d1 x))
  let low : ℝ := A * Real.exp (-5 * beta * a) * ((beta * t / 3) ^ 2 / 16)
  have hF : ∀ x, 0 ≤ F x := by
    intro x
    dsimp [F, density, hellKernel]
    positivity
  have hdelta : 0 ≤ beta * t / 3 := by positivity
  have hbound (s : Set (Chart d)) (hsmeas : MeasurableSet s)
      (hsfinite : (volume : Measure (Chart d)) s ≠ ∞)
      (hsvol : (volume : Measure (Chart d)).real s = capVolume d a)
      (hspatch : s ⊆ patch a)
      (hynorm : ∀ y ∈ s, ‖y‖ ≤ 5 * a)
      (hysep : ∀ y ∈ s,
        beta * t / 3 ≤ logRatio b beta ‖y‖ ‖y - t • u‖ ∨
        logRatio b beta ‖y‖ ‖y - t • u‖ ≤ -(beta * t / 3)) :
      localCoefficient d a A beta * t ^ 2 ≤ ∫ x, F x ∂μ := by
    have hmap := hFi.mono_measure hvol
    have hcomp := hmap.comp_measurable hc
    have hsi : IntegrableOn (fun y => F (chart y)) s volume :=
      hcomp.mono_measure (Measure.restrict_mono hspatch le_rfl)
    have hlow : ∀ y ∈ s, low ≤ F (chart y) := by
      intro y hy
      have hdensity : A * Real.exp (-5 * beta * a) ≤ density A beta ‖y‖ := by
        apply mul_le_mul_of_nonneg_left _ hA.le
        apply Real.exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_left (hynorm y hy) hbeta.le
        nlinarith
      have hhell := hell_kernel_separated _ _ hdelta hsmall (hysep y hy)
      have hp : 0 ≤ density A beta ‖y‖ := by dsimp [density]; positivity
      have h := mul_le_mul hdensity hhell (by positivity) hp
      dsimp [low, F]
      rw [hd0 y (hspatch hy), hd1 y (hspatch hy)]
      exact h
    have hmass := setIntegral_ge_of_const_le_real hsmeas hsfinite hlow hsi
    rw [hsvol] at hmass
    have hglobal := chart_cap_integral_le μ chart a s F hc hvol hspatch hF hFi
    have h := hmass.trans hglobal
    convert h using 1 <;> dsimp [localCoefficient, low] <;> ring
  rcases cap_log_separation a t beta b u ha ht hta hbeta.le hu with hpos | hneg
  · apply hbound (positiveCap a u) Metric.isClosed_closedBall.measurableSet
      measure_closedBall_lt_top.ne (cap_volume a u).1 (positive_cap_subset_patch a u ha hu)
    · intro y hy
      exact (positive_cap_geometry u y a t hu ha ht hta
        (by simpa [positiveCap, Metric.mem_closedBall, dist_eq_norm] using hy)).1
    · intro y hy
      exact Or.inl (hpos y hy)
  · apply hbound (negativeCap a u) Metric.isClosed_closedBall.measurableSet
      measure_closedBall_lt_top.ne (cap_volume a u).2 (negative_cap_subset_patch a u ha hu)
    · intro y hy
      exact (negative_cap_geometry u y a t hu ha ht hta
        (by simpa [negativeCap, Metric.mem_closedBall, dist_eq_norm] using hy)).1
    · intro y hy
      exact Or.inr (hneg y hy)

theorem hell_integral_le_kl {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (p z : Ω → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hh : Integrable (fun x => p x * hellKernel (z x)) μ)
    (hk : Integrable (fun x => p x * klKernel (z x)) μ) :
    hellIntegral μ p z ≤ klIntegral μ p z := by
  apply integral_mono hh hk
  intro x
  exact mul_le_mul_of_nonneg_left (hell_kernel_le_kl (z x)) (hp x)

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
  by_cases hh0 : ‖h‖ = 0
  · rw [hh0]
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero]
    apply integral_nonneg
    intro x
    dsimp [density, hellKernel]
    positivity
  let u : Chart d := ‖h‖⁻¹ • h
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg h))]
    exact inv_mul_cancel₀ hh0
  have htu : ‖h‖ • u = h := by
    dsimp [u]
    rw [smul_smul, mul_inv_cancel₀ hh0, one_smul]
  apply euclidean_patch_information_lower μ chart d0 d1 a ‖h‖ A beta b u ha
    (norm_nonneg h) hh hA hbeta hsmall hu hc hvol hd0
  · simpa [htu] using hd1
  · exact hFi

/-- With `q=p*exp(z)` normalized, the nonnegative kernel is the actual KL
    integrand after the zero integral of `q-p` is removed. -/
theorem normalized_kl_identity {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (p z : Ω → ℝ)
    (hp : Integrable p μ) (hq : Integrable (fun x => p x * Real.exp (z x)) μ)
    (hpz : Integrable (fun x => p x * z x) μ)
    (hpn : ∫ x, p x ∂μ = 1) (hqn : ∫ x, p x * Real.exp (z x) ∂μ = 1) :
    klIntegral μ p z = -(∫ x, p x * z x ∂μ) := by
  have heq : (fun x => p x * klKernel (z x)) =
      (fun x => (p x * Real.exp (z x) - p x) - p x * z x) := by
    funext x
    dsimp [klKernel]
    ring
  dsimp [klIntegral]
  have hqp : Integrable (fun x => p x * Real.exp (z x) - p x) μ := hq.sub hp
  rw [heq, integral_sub hqp hpz, integral_sub hq hp, hpn, hqn]
  ring

theorem normalized_kl_upper {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (p z : Ω → ℝ) (B : ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hp : Integrable p μ)
    (hk : Integrable (fun x => p x * klKernel (z x)) μ)
    (hpn : ∫ x, p x ∂μ = 1) (hB : 0 ≤ B) (hz : ∀ x, |z x| ≤ B) :
    klIntegral μ p z ≤ B ^ 2 * Real.exp B := by
  have h := integral_mono hk (hp.const_mul (B ^ 2 * Real.exp B))
    (fun x => by
      have hh := mul_le_mul_of_nonneg_left (kl_kernel_upper (z x) B hB (hz x)) (hp0 x)
      simpa [mul_comm] using hh)
  rw [integral_const_mul, hpn, mul_one] at h
  exact h

/-- Normalization supplies the missing truth-dependent normalizer bound. -/
theorem normalizer_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (p q delta : Ω → ℝ) (b beta t : ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hp : Integrable p μ) (hq : Integrable q μ)
    (hpn : ∫ x, p x ∂μ = 1) (hqn : ∫ x, q x ∂μ = 1)
    (hbeta : 0 ≤ beta) (hd : ∀ x, |delta x| ≤ t)
    (hqdef : ∀ x, q x = p x * Real.exp (b - beta * delta x)) :
    |b| ≤ beta * t := by
  have hlo : ∫ x, Real.exp (b - beta * t) * p x ∂μ ≤ ∫ x, q x ∂μ := by
    apply integral_mono (hp.const_mul _) hq
    intro x
    dsimp only
    rw [hqdef x, mul_comm (Real.exp _) (p x)]
    apply mul_le_mul_of_nonneg_left _ (hp0 x)
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left (abs_le.mp (hd x)).2 hbeta
    linarith
  have hhi : ∫ x, q x ∂μ ≤ ∫ x, Real.exp (b + beta * t) * p x ∂μ := by
    apply integral_mono hq (hp.const_mul _)
    intro x
    dsimp only
    rw [hqdef x, mul_comm (Real.exp _) (p x)]
    apply mul_le_mul_of_nonneg_left _ (hp0 x)
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left (abs_le.mp (hd x)).1 hbeta
    linarith
  rw [integral_const_mul, hpn, hqn, mul_one] at hlo hhi
  have hbhi := Real.exp_le_one_iff.mp hlo
  have hblo := Real.one_le_exp_iff.mp hhi
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem full_log_ratio_bound (b beta t delta : ℝ) (hbeta : 0 ≤ beta)
    (hb : |b| ≤ beta * t) (hd : |delta| ≤ t) :
    |b - beta * delta| ≤ 2 * beta * t := by
  calc
    |b - beta * delta| ≤ |b| + |beta * delta| := abs_sub _ _
    _ = |b| + beta * |delta| := by rw [abs_mul, abs_of_nonneg hbeta]
    _ ≤ beta * t + beta * t := add_le_add hb (mul_le_mul_of_nonneg_left hd hbeta)
    _ = 2 * beta * t := by ring

end SupertreeRate
