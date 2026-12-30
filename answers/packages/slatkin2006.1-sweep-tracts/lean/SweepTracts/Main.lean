module

public import SweepTracts.Defs

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

private theorem half_line_exp (a : ℝ) (ha : 0 < a) :
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-a * x)) = 1/a := by
  rw [integral_exp_mul_Ioi (neg_neg_of_pos ha)]
  simp

/-- `prop:overlay` Threshold for independent exponential capture. -/
theorem concordance_profile (p q a x : ℝ) (hp : 0 ≤ p ∧ p < 1)
    (hq : p < q ∧ q < 1) (ha : 0 < a) :
    q ≤ concordance p a x ↔ |x| ≤ Real.log ((1 - p) / (q - p)) / a := by
  have hd : 0 < q-p := sub_pos.mpr hq.1
  have hu : 0 < 1-p := sub_pos.mpr hp.2
  rw [le_div_iff₀ ha, Real.le_log_iff_exp_le (div_pos hu hd),
      le_div_iff₀ hd, mul_comm |x| a]
  unfold concordance overlay captureProbability
  rw [neg_mul, Real.exp_neg]
  have he := Real.exp_pos (a * |x|)
  constructor
  · intro h
    field_simp at h
    linarith
  · intro h
    field_simp
    linarith

/-- `prop:overlay` Covariance under an independent overlay. -/
theorem overlay_covariance (p joint x y xy : ℝ) :
    twoSiteConcordance p joint x y xy - overlay p x * overlay p y =
      covarianceAfterCapture p (joint - p ^ 2) x y xy := by
  simp [twoSiteConcordance, Fintype.sum_prod_type, neutralMass,
    captureMass, overlay, covarianceAfterCapture]
  ring

/-- `prop:overlay` Expected increase of total concordant measure. -/
theorem integrated_concordance_gain (p a : ℝ) (ha : 0 < a) :
    (∫ x : ℝ, (concordance p a x - p)) = 2 * (1 - p) / a := by
  have eq (x : ℝ) : concordance p a x - p = (1-p) * Real.exp (-a * |x|) := by
    unfold concordance overlay captureProbability
    ring
  simp_rw [eq]
  rw [integral_const_mul, integral_comp_abs (f := fun x => Real.exp (-a * x)),
    half_line_exp a ha]
  ring

/-- `thm:tract` Finite weighted form of the mean identity. -/
theorem one_sided_mean_addition {I J : Type} [Fintype I] [Fintype J]
    (captureWeight : I → ℝ) (neutralWeight : J → ℝ) (reach : I → ℝ)
    (residual : I → J → ℝ) (μ : ℝ)
    (hc : (∑ i, captureWeight i) = 1) (hn : (∑ j, neutralWeight j) = 1)
    (hstationary : ∀ i, (∑ j, neutralWeight j * residual i j) = μ) :
    (∑ i, ∑ j, captureWeight i * neutralWeight j * (reach i + residual i j)) =
      (∑ i, captureWeight i * reach i) + μ := by
  have row (i : I) :
      (∑ j, captureWeight i * neutralWeight j * (reach i + residual i j)) =
      captureWeight i * reach i + captureWeight i * μ := by
    simp_rw [mul_assoc, mul_add]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.sum_mul, hn, one_mul, hstationary]
  simp_rw [row]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hc, one_mul]

/-- `thm:tract` Laplace transform for the capture core. -/
theorem exponential_core_transform (a z : ℝ) (ha : 0 < a) (hz : 0 ≤ z) :
    (∫ x in Set.Ioi (0 : ℝ), ∫ y in Set.Ioi (0 : ℝ),
        a ^ 2 * Real.exp (-(a + z) * (x + y))) = (a / (a + z)) ^ 2 := by
  have hp := add_pos_of_pos_of_nonneg ha hz
  have eq (x y : ℝ) : a ^ 2 * Real.exp (-(a+z)*(x+y)) =
      (a ^ 2 * Real.exp (-(a+z)*x)) * Real.exp (-(a+z)*y) := by
    rw [mul_add, Real.exp_add, mul_assoc]
  simp_rw [eq, integral_const_mul, half_line_exp _ hp]
  rw [integral_mul_const, integral_const_mul, half_line_exp _ hp]
  ring

/-- `thm:markov` Conditional one-sided transform in a two-state chain. -/
theorem markov_capture_transform (a β δ z : ℝ) (i : Bool)
    (ha : 0 < a) (hβ : 0 < β) (hδ : 0 < δ) (hz : 0 ≤ z) :
    (∫ t in Set.Ioi (0 : ℝ),
        a * Real.exp (-(a + z) * t) * (1 - z / (β + z) * boundaryConcordance β δ t i)) =
      markovTransform a β δ z i := by
  let D := (if i then (1:ℝ) else 0) - stationaryP β δ
  let A := a * (1-z/(β+z)*stationaryP β δ)
  let B := a * (z/(β+z)*D)
  have hp : 0 < a + z := by positivity
  have hq : 0 < a + z + β + δ := by positivity
  have eq (t : ℝ) :
      a * Real.exp (-(a+z)*t) * (1-z/(β+z)*boundaryConcordance β δ t i) =
        A * Real.exp (-(a+z)*t) - B * Real.exp (-(a+z+β+δ)*t) := by
    have he : -(a+z+β+δ)*t = -(a+z)*t + -(β+δ)*t := by ring
    rw [he, Real.exp_add]
    unfold A B D boundaryConcordance
    ring
  have ia := (integrableOn_exp_mul_Ioi (neg_neg_of_pos hp) 0)
  have ib := (integrableOn_exp_mul_Ioi (neg_neg_of_pos hq) 0)
  unfold IntegrableOn at ia ib
  simp_rw [eq]
  rw [integral_sub (ia.const_mul A) (ib.const_mul B), integral_const_mul, integral_const_mul,
      half_line_exp _ hp, half_line_exp _ hq]
  unfold A B D markovTransform
  ring

/-- `thm:markov` Mean width gain given central neutral agreement. -/
theorem concordant_conditional_gain (a β δ : ℝ)
    (ha : 0 < a) (hβ : 0 < β) (hδ : 0 < δ) :
    2 * oneSideMean a β δ true - 2 / β = 2 * (β + δ) / (a * (a + β + δ)) := by
  simp only [oneSideMean, stationaryP, ↓reduceIte]
  field_simp
  ring

end SweepTracts
