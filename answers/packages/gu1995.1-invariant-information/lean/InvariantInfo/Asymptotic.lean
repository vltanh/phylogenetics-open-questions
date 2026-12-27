import InvariantInfo.Algebra
import InvariantInfo.Gamma

open Filter
open scoped BigOperators Topology

namespace InvariantInfo

private lemma linear_remainder {κ : Type*} [Fintype κ]
    (m f b : κ → ℝ) (a t : ℝ) :
    t*((∑ j, m j*f j)/a-(∑ j, m j)*t-(∑ j, m j*b j)) =
      ∑ j, m j*(t*(f j/a-t-b j)) := by
  classical
  calc
    _ = t*∑ j, (m j*f j/a-m j*t-m j*b j) := by
      simp only [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring

private lemma linear_derivative_remainder {κ : Type*} [Fintype κ]
    (m f b : κ → ℝ) (t : ℝ) :
    t*((∑ j, m j*f j)-(∑ j, m j)*t-(∑ j, m j*b j)+(∑ j, m j)) =
      ∑ j, m j*(t*(f j-t-b j+1)) := by
  classical
  calc
    _ = t*∑ j, (m j*f j-m j*t-m j*b j+m j) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring

section Spectral
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable (M : ι → κ → ℝ) (s : κ → ℝ) (hs : ∀ j, 0 < s j)
include hs

theorem spectral_hasDerivAt (i : ι) (t : ℝ) :
    HasDerivAt (fun alpha => ∑ j, M i j * deficit (s j) alpha)
      (spectralSlope M s t i) (shape t) := by
  classical
  apply HasDerivAt.fun_sum
  intro j _
  exact (slope_hasDerivAt (s j) t (hs j)).const_mul (M i j)

theorem spectral_probability_remainder (i : ι) :
    Tendsto (fun t => t*(spectralProb M s t i/shape t-
      spectralLeading M i*t-spectralIntercept M s i)) atTop (𝓝 0) := by
  classical
  have h := tendsto_finsetSum Finset.univ fun j _ =>
    (gamma_probability_remainder (s j) (hs j)).const_mul (M i j)
  simp only [mul_zero, Finset.sum_const_zero] at h
  apply h.congr
  intro t
  symm
  exact linear_remainder (M i) (fun j => gammaDeficit (s j) t)
    (fun j => Real.log (s j)) (shape t) t

theorem spectral_derivative_remainder (i : ι) :
    Tendsto (fun t => t*(spectralSlope M s t i-
      spectralLeading M i*t-spectralIntercept M s i+spectralLeading M i)) atTop (𝓝 0) := by
  classical
  have h := tendsto_finsetSum Finset.univ fun j _ =>
    (gamma_derivative_remainder (s j) (hs j)).const_mul (M i j)
  simp only [mul_zero, Finset.sum_const_zero] at h
  apply h.congr
  intro t
  symm
  exact linear_derivative_remainder (M i) (fun j => slope (s j) t)
    (fun j => Real.log (s j)) t

end Spectral

private lemma remainder_leading (f : ℝ → ℝ) (a b : ℝ)
    (h : Tendsto (fun t => t*(f t-a*t-b)) atTop (𝓝 0)) :
    Tendsto (fun t => f t/t) atTop (𝓝 a) := by
  have hb := tendsto_inv_atTop_zero.const_mul b
  have he := h.mul (tendsto_inv_atTop_zero.pow 2)
  have ht : Tendsto (fun t => a+b*t⁻¹+(t*(f t-a*t-b))*(t⁻¹)^2) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds.add hb).add he
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  field_simp [ht.ne']
  <;> ring

section GeneralLimits
variable {ι : Type*} [Fintype ι]
variable (q d : ℝ → ι → ℝ) (a b : ι → ℝ)
variable (hq : ∀ i, Tendsto (fun t => t*(q t i/shape t-a i*t-b i)) atTop (𝓝 0))
variable (hd : ∀ i, Tendsto (fun t => t*(d t i-a i*t-b i+a i)) atTop (𝓝 0))
include hq hd

lemma probability_leading (i : ι) :
    Tendsto (fun t => q t i/(shape t*t)) atTop (𝓝 (a i)) := by
  simpa only [div_div] using remainder_leading (fun t => q t i/shape t) (a i) (b i) (hq i)

lemma derivative_leading (i : ι) :
    Tendsto (fun t => d t i/t) atTop (𝓝 (a i)) := by
  apply remainder_leading (fun t => d t i) (a i) (b i-a i)
  apply (hd i).congr
  intro t
  ring

/-- Lemma 3.2: the first noncancelling term of every cross-product. -/
theorem cross_limit (i j : ι) :
    Tendsto (fun t => (q t i*d t j-q t j*d t i)/shape t)
      atTop (𝓝 (a i*b j-a j*b i)) := by
  have hdi := derivative_leading q d a b hq hd i
  have hdj := derivative_leading q d a b hq hd j
  have hai : Tendsto (fun t => a i+b i/t) atTop (𝓝 (a i)) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul (b i))
  have haj : Tendsto (fun t => a j+b j/t) atTop (𝓝 (a j)) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul (b j))
  have h := (((((hq i).mul hdj).sub ((hq j).mul hdi)).add (hai.mul (hd j))).sub
    (haj.mul (hd i))).add (tendsto_const_nhds (x := a i*b j-a j*b i))
  simp only [zero_mul, mul_zero, sub_self, zero_add, sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  field_simp [ht.ne', (shape_pos t).ne']
  <;> ring

omit hq hd in
private lemma wedge_rescale (x y z e t : ℝ) (he : e ≠ 0) (ht : t ≠ 0) :
    (z/e)^2/((x/(e*t))*(y/(e*t))) = t^2*(z^2/(x*y)) := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  field_simp [he, ht, hx, hy]
  <;> ring

omit hq hd in
private lemma energy_rescale (x y e t : ℝ) (he : e ≠ 0) (ht : t ≠ 0) :
    (y/t)^2/(x/(e*t)) = (e/t)*(y^2/x) := by
  by_cases hx : x = 0
  · simp [hx]
  field_simp [he, ht, hx]
  <;> ring

lemma scaled_wedge_limit (ha : ∀ i, a i ≠ 0) :
    Tendsto (fun t => t^2*wedge (q t) (d t)) atTop (𝓝 (wedge a b)) := by
  classical
  have hc (i j : ι) :=
    ((cross_limit q d a b hq hd i j).pow 2).div
      ((probability_leading q d a b hq hd i).mul
        (probability_leading q d a b hq hd j)) (mul_ne_zero (ha i) (ha j))
  have h := (tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ => hc i j).const_mul (1/2 : ℝ)
  change Tendsto _ atTop (𝓝 (wedge a b)) at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simp only [Pi.div_apply, Pi.mul_apply, Pi.pow_apply, wedge_rescale _ _ _ _ _ (shape_pos t).ne' ht.ne']
  unfold wedge
  simp_rw [← Finset.mul_sum]
  ring

lemma scaled_energy_limit (ha : ∀ i, a i ≠ 0) :
    Tendsto (fun t => (shape t/t)*slopeEnergy (q t) (d t))
      atTop (𝓝 (∑ i, a i)) := by
  classical
  have hc (i : ι) := ((derivative_leading q d a b hq hd i).pow 2).div
    (probability_leading q d a b hq hd i) (ha i)
  have h := tendsto_finsetSum Finset.univ fun i _ => hc i
  have hend : (∑ i, (a i)^2/a i) = ∑ i, a i := by
    apply Finset.sum_congr rfl
    intro i _
    field_simp [ha i]
  rw [hend] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simp only [Pi.div_apply, Pi.pow_apply, energy_rescale _ _ _ _ (shape_pos t).ne' ht.ne']
  exact (Finset.mul_sum ..).symm

lemma mass_scaled_limit :
    Tendsto (fun t => mass (q t)/(shape t*t)) atTop (𝓝 (∑ i, a i)) := by
  classical
  have h := tendsto_finsetSum Finset.univ fun i _ => probability_leading q d a b hq hd i
  simpa [mass, Finset.sum_div] using h

lemma mass_zero : Tendsto (fun t => mass (q t)) atTop (𝓝 0) := by
  have h := (mass_scaled_limit q d a b hq hd).mul (shape_poly_zero 1)
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  field_simp [ht.ne', (shape_pos t).ne']

lemma profiled_denominator_limit (w : ℝ) (ha : ∀ i, a i ≠ 0) :
    Tendsto (fun t => (shape t/t)*
      (slopeEnergy (q t) (d t)-w*wedge (q t) (d t)))
      atTop (𝓝 (∑ i, a i)) := by
  have he : Tendsto (fun t => shape t/t^3) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, inv_pow] using shape_zero.mul (tendsto_inv_atTop_zero.pow 3)
  have h := (scaled_energy_limit q d a b hq hd ha).sub
    ((he.mul (scaled_wedge_limit q d a b hq hd ha)).const_mul w)
  simp only [zero_mul, mul_zero, sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  field_simp [ht.ne']
  <;> ring

/-- Theorem 3.3, algebraic core: the profiled leading constant for finite categories. -/
theorem closed_information_limit (w : ℝ) (hw : w ≠ 0) (ha : ∀ i, a i ≠ 0)
    (hK : (∑ i, a i) ≠ 0) :
    Tendsto (fun t => (t^3/shape t)*closedInfo w (q t) (d t))
      atTop (𝓝 (leadingConstant a b/w)) := by
  have h := (scaled_wedge_limit q d a b hq hd ha).div
    ((profiled_denominator_limit q d a b hq hd w ha).const_mul w) (mul_ne_zero hw hK)
  have hend : wedge a b/(w*(∑ i, a i)) = leadingConstant a b/w := by
    rw [leading_wedge a b ha hK]
    field_simp [hw, hK]
    <;> ring
  rw [hend] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  unfold closedInfo
  simp only [Pi.div_apply, Pi.mul_apply, Pi.sub_apply]
  by_cases hd0 : slopeEnergy (q t) (d t)-w*wedge (q t) (d t) = 0
  · simp [hd0]
  field_simp [hw, hd0, ht.ne', (shape_pos t).ne']
  <;> ring

lemma eventually_probability_positive (ha : ∀ i, 0 < a i) :
    ∀ᶠ t : ℝ in atTop, ∀ i, 0 < q t i := by
  classical
  apply Filter.eventually_all.2
  intro i
  have h := (probability_leading q d a b hq hd i).eventually (lt_mem_nhds (ha i))
  filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with t ht htp
  exact (div_pos_iff_of_pos_right (mul_pos (shape_pos t) htp)).mp ht

lemma eventually_probability_nonzero (ha : ∀ i, 0 < a i) :
    ∀ᶠ t : ℝ in atTop, ∀ i, q t i ≠ 0 := by
  classical
  apply Filter.eventually_all.2
  intro i
  have h := (probability_leading q d a b hq hd i).eventually (lt_mem_nhds (ha i))
  filter_upwards [h] with t ht
  intro hz
  simp [hz] at ht

/-- Theorem 3.3: the limit is for the actual Fisher Schur complement. -/
theorem efficient_information_limit (w : ℝ) (hw : w ≠ 0) (ha : ∀ i, 0 < a i)
    (hK : (∑ i, a i) ≠ 0) :
    Tendsto (fun t => (t^3/shape t)*efficientInfo w (q t) (d t))
      atTop (𝓝 (leadingConstant a b/w)) := by
  have han : ∀ i, a i ≠ 0 := fun i => (ha i).ne'
  have hk := (mass_zero q d a b hq hd).const_mul w
  have hz : Tendsto (fun t => 1-w*mass (q t)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hk
  have hden := profiled_denominator_limit q d a b hq hd w han
  have hdennz := hden.eventually (eventually_ne_nhds hK)
  have hznz := hz.eventually (eventually_ne_nhds (show (1 : ℝ) ≠ 0 by norm_num))
  apply (closed_information_limit q d a b hq hd w hw han hK).congr'
  filter_upwards [eventually_probability_nonzero q d a b hq hd ha, hznz, hdennz]
    with t hqt hzt hdt
  have hdt' : slopeEnergy (q t) (d t)-w*wedge (q t) (d t) ≠ 0 := by
    intro hzero
    simp [hzero] at hdt
  rw [efficientInfo_formula w (q t) (d t) hw hqt hzt hdt']

/-- Theorem 3.3: the known-shape information has the much larger alpha log(1/alpha) scale. -/
theorem known_information_limit (w : ℝ) (hw : w ≠ 0) (ha : ∀ i, 0 < a i) :
    Tendsto (fun t => fisherWW w (q t)/(shape t*t))
      atTop (𝓝 ((∑ i, a i)/w)) := by
  have hz : Tendsto (fun t => 1-w*mass (q t)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub ((mass_zero q d a b hq hd).const_mul w)
  have h := (mass_scaled_limit q d a b hq hd).div (hz.const_mul w) (by simpa using hw)
  simp only [mul_one] at h
  apply h.congr'
  filter_upwards [eventually_probability_nonzero q d a b hq hd ha,
    hz.eventually (eventually_ne_nhds (show (1 : ℝ) ≠ 0 by norm_num)),
    eventually_gt_atTop (0 : ℝ)] with t hqt hzt ht
  rw [fisherWW_formula w (q t) hw hqt hzt]
  simp only [Pi.div_apply, Pi.mul_apply]
  field_simp [hw, hzt, ht.ne', (shape_pos t).ne']
  <;> ring

end GeneralLimits

section FinalSpectral
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Theorem 3.3, gamma specialization: all remainder premises are discharged. -/
theorem spectral_information_limit (M : ι → κ → ℝ) (s : κ → ℝ)
    (hs : ∀ j, 0 < s j) (ha : ∀ i, 0 < spectralLeading M i)
    (hK : (∑ i, spectralLeading M i) ≠ 0) (w : ℝ) (hw : w ≠ 0) :
    Tendsto (fun t => (t^3/shape t)*efficientInfo w
      (spectralProb M s t) (spectralSlope M s t))
      atTop (𝓝 (leadingConstant (spectralLeading M) (spectralIntercept M s)/w)) :=
  efficient_information_limit (spectralProb M s) (spectralSlope M s)
    (spectralLeading M) (spectralIntercept M s)
    (spectral_probability_remainder M s hs) (spectral_derivative_remainder M s hs)
    w hw ha hK

theorem spectral_known_limit (M : ι → κ → ℝ) (s : κ → ℝ)
    (hs : ∀ j, 0 < s j) (ha : ∀ i, 0 < spectralLeading M i)
    (w : ℝ) (hw : w ≠ 0) :
    Tendsto (fun t => fisherWW w (spectralProb M s t)/(shape t*t))
      atTop (𝓝 ((∑ i, spectralLeading M i)/w)) :=
  known_information_limit (spectralProb M s) (spectralSlope M s)
    (spectralLeading M) (spectralIntercept M s)
    (spectral_probability_remainder M s hs) (spectral_derivative_remainder M s hs)
    w hw ha

end FinalSpectral

end InvariantInfo
