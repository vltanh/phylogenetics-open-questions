import CriticalTKF.Defs

noncomputable section
open Set MeasureTheory

namespace CriticalTKF

theorem generator_first_second (α n : ℝ) :
    generator α (fun x => x) n = α ∧
    generator α (fun x => x ^ 2) n = (2 * α + 2) * n + α := by
  constructor <;> simp only [generator] <;> ring

private theorem constant_on_nonnegative {f : ℝ → ℝ}
    (h : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt f 0 (Ici 0) x)
    {t : ℝ} (ht : 0 ≤ t) : f t = f 0 := by
  have hb := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := 0) (f' := fun _ => (0 : ℝ)) h (by intro x hx; simp)
    (convex_Ici (0 : ℝ)) (show (0 : ℝ) ∈ Ici 0 by simp) ht
  have hz : ‖f t - f 0‖ = 0 := le_antisymm (by simpa using hb) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

theorem moment_curve_solution {α m₀ s₀ t : ℝ} (c : MomentCurve α m₀ s₀)
    (ht : 0 ≤ t) :
    c.mean t = meanFlow α m₀ t ∧ c.second t = secondFlow α m₀ s₀ t := by
  have hm : ∀ u, 0 ≤ u → c.mean u = meanFlow α m₀ u := by
    intro u hu
    have hd : ∀ x ∈ Ici (0 : ℝ),
        HasDerivWithinAt (fun y => c.mean y - (m₀ + α * y)) 0 (Ici 0) x := by
      intro x hx
      have hl : HasDerivWithinAt (fun y => m₀ + α * y) α (Ici 0) x := by
        simpa using ((((hasDerivAt_id x).const_mul α).const_add m₀).hasDerivWithinAt
          (s := Ici 0))
      convert (c.mean_deriv x hx).sub hl using 1 <;> simp
    have hc := constant_on_nonnegative hd hu
    simp only [c.mean_zero, mul_zero, add_zero, sub_self] at hc
    exact sub_eq_zero.mp hc
  refine ⟨hm t ht, ?_⟩
  have hd : ∀ x ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun y => c.second y - secondFlow α m₀ s₀ y) 0 (Ici 0) x := by
    intro x hx
    have hpoly : HasDerivAt (secondFlow α m₀ s₀)
        ((2 * α + 2) * meanFlow α m₀ x + α) x := by
      convert ((((hasDerivAt_id x).const_mul ((2 * α + 2) * m₀ + α)).const_add s₀).add
        (((hasDerivAt_id x).pow 2).const_mul (α * (α + 1)))) using 1 <;>
        (first | rfl | simp [secondFlow, meanFlow] <;> ring)
    convert (c.second_deriv x hx).sub hpoly.hasDerivWithinAt using 1
    rw [hm x hx]
    ring
  have hc := constant_on_nonnegative hd ht
  simp only [secondFlow, c.second_zero, mul_zero, zero_pow (by decide : 2 ≠ 0),
    add_zero, sub_self] at hc
  exact sub_eq_zero.mp hc

theorem variance_from_second (α m v t : ℝ) :
    secondFlow α m (v + m ^ 2) t - (meanFlow α m t) ^ 2 =
      varianceFlow α m v t := by
  simp only [secondFlow, meanFlow, varianceFlow]
  ring

theorem moment_flow_composition (α m v s t : ℝ) :
    meanFlow α (meanFlow α m s) t = meanFlow α m (s + t) ∧
    varianceFlow α (meanFlow α m s) (varianceFlow α m v s) t =
      varianceFlow α m v (s + t) := by
  constructor <;> simp only [meanFlow, varianceFlow] <;> ring

/-- The two tower identities supplied by conditionally independent daughter branches
are kept explicit. Their consequence is proved for arbitrary probability spaces. -/
theorem fork_covariance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A X Y : Ω → ℝ) (a b : ℝ)
    (hA : Integrable A μ) (hA2 : Integrable (fun ω => A ω ^ 2) μ)
    (hX : (∫ ω, X ω ∂μ) = (∫ ω, A ω ∂μ) + a)
    (hY : (∫ ω, Y ω ∂μ) = (∫ ω, A ω ∂μ) + b)
    (hXY : (∫ ω, X ω * Y ω ∂μ) = (∫ ω, (A ω + a) * (A ω + b) ∂μ)) :
    (∫ ω, X ω * Y ω ∂μ) - (∫ ω, X ω ∂μ) * (∫ ω, Y ω ∂μ) =
      (∫ ω, A ω ^ 2 ∂μ) - (∫ ω, A ω ∂μ) ^ 2 := by
  have hexpand : (∫ ω, (A ω + a) * (A ω + b) ∂μ) =
      (∫ ω, A ω ^ 2 ∂μ) + (a + b) * (∫ ω, A ω ∂μ) + a * b := by
    calc
      _ = ∫ ω, (A ω ^ 2 + (a + b) * A ω) + a * b ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun ω => by ring)
      _ = _ := by
        have hscaled : Integrable (fun ω => (a + b) * A ω) μ := hA.const_mul _
        have hsum : Integrable (fun ω => A ω ^ 2 + (a + b) * A ω) μ := hA2.add hscaled
        rw [integral_add hsum (integrable_const (a * b)),
          integral_add hA2 hscaled, integral_const_mul]
        simp
  rw [hXY, hexpand, hX, hY]
  ring

end CriticalTKF
