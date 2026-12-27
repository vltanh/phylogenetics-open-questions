module

public import HybridConsistency.Tilt

@[expose] public section
namespace HybridConsistency

open scoped BigOperators

theorem channel_is_probability (a : ℝ) (p : Fin 3 → ℝ)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) (j : Fin 3) :
    (∀ i, 0 ≤ channel a p i j ∧ channel a p i j ≤ 1) ∧
    ∑ i, channel a p i j = 1 := by
  constructor
  · intro i
    have hpi : p i ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum (fun z _ => hp z) (Finset.mem_univ i)
    have hnon := mul_nonneg (sub_nonneg.mpr ha1) (hp i)
    have hbound := mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hpi)
    unfold channel
    split_ifs <;> constructor <;> nlinarith [hp i, hnon, hbound]
  · have hp' : p 0 + (p 1 + p 2) = 1 := by
      simpa [Fin.sum_univ_succ] using hsum
    have hmul : (1 - a) * (p 0 + (p 1 + p 2)) = 1 - a := by rw [hp']; ring
    fin_cases j <;> simp [channel, Fin.sum_univ_succ] <;> nlinarith [hmul]

theorem calibrated_gap_formula (a theta : ℝ) (p : Fin 3 → ℝ) :
    calibratedScore (mscMasses theta) a p 0 -
      calibratedScore (mscMasses theta) a p 1 =
      channelGap a (p 0) (p 1) theta ∧
    calibratedScore (mscMasses theta) a p 0 -
      calibratedScore (mscMasses theta) a p 2 =
      channelGap a (p 0) (p 2) theta := by
  constructor <;>
    simp [calibratedScore, mscMasses, channel, channelGap,
      channelSlope, channelIntercept, Fin.sum_univ_succ]
    <;> ring

theorem channel_slope_nonnegative (a p q : ℝ) (ha : 0 ≤ a)
    (ha1 : a ≤ 1) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 ≤ channelSlope a p q := by
  unfold channelSlope
  have h1 : 0 ≤ 1 - a := sub_nonneg.mpr ha1
  positivity

theorem gap_mono (a p q theta eta : ℝ) (ha : 0 ≤ a)
    (ha1 : a ≤ 1) (hp : 0 ≤ p) (hq : 0 ≤ q) (ht : theta ≤ eta) :
    channelGap a p q theta ≤ channelGap a p q eta := by
  have hC := channel_slope_nonnegative a p q ha ha1 hp hq
  unfold channelGap
  exact add_le_add_left (mul_le_mul_of_nonneg_left ht hC) _

theorem hybrid_preserves_support (k f a p q : ℝ)
    (hk : 1 ≤ k) (hf : 0 ≤ f) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hgood : 0 < channelGap a p q (mscContrast f)) :
    0 < channelGap a p q (tiltContrast k f) := by
  exact lt_of_lt_of_le hgood
    (gap_mono a p q (mscContrast f) (tiltContrast k f)
      ha ha1 hp hq (tilt_contrast_dominates k f hk hf))

theorem mixture_preserves_support {ι : Type*} [Fintype ι]
    (w a p q : ι → ℝ) (k f : ℝ) (hk : 1 ≤ k) (hf : 0 ≤ f)
    (hw : ∀ h, 0 ≤ w h) (ha : ∀ h, 0 ≤ a h) (ha1 : ∀ h, a h ≤ 1)
    (hp : ∀ h, 0 ≤ p h) (hq : ∀ h, 0 ≤ q h)
    (hgood : 0 < mixtureGap w a p q (mscContrast f)) :
    0 < mixtureGap w a p q (tiltContrast k f) := by
  apply lt_of_lt_of_le hgood
  unfold mixtureGap
  apply Finset.sum_le_sum
  intro h _
  apply mul_le_mul_of_nonneg_left _ (hw h)
  exact gap_mono (a h) (p h) (q h) (mscContrast f) (tiltContrast k f)
    (ha h) (ha1 h) (hp h) (hq h) (tilt_contrast_dominates k f hk hf)

theorem rate_mixture_preserves_support {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (w a p q : ι → ℝ) (r Z k : ρ → ℝ) (f : ℝ)
    (hf : 0 ≤ f) (hw : ∀ h, 0 ≤ w h) (ha : ∀ h, 0 ≤ a h)
    (ha1 : ∀ h, a h ≤ 1) (hp : ∀ h, 0 ≤ p h) (hq : ∀ h, 0 ≤ q h)
    (hr : ∀ t, 0 ≤ r t) (hZ : ∀ t, 0 < Z t) (hk : ∀ t, 1 ≤ k t)
    (hrpos : ∃ t, 0 < r t)
    (hgood : 0 < mixtureGap w a p q (mscContrast f)) :
    0 < ∑ t, r t * Z t * mixtureGap w a p q (tiltContrast (k t) f) := by
  have hg : ∀ t, 0 < mixtureGap w a p q (tiltContrast (k t) f) := by
    intro t
    exact mixture_preserves_support w a p q (k t) f (hk t) hf hw ha ha1 hp hq hgood
  obtain ⟨t, ht⟩ := hrpos
  have hterm : 0 < r t * Z t * mixtureGap w a p q (tiltContrast (k t) f) :=
    mul_pos (mul_pos ht (hZ t)) (hg t)
  apply hterm.trans_le
  exact Finset.single_le_sum
    (fun j _ => mul_nonneg (mul_nonneg (hr j) (hZ j).le) (hg j).le)
    (Finset.mem_univ t)

theorem score_scaling (m : Fin 3 → ℝ) (a c : ℝ)
    (p : Fin 3 → ℝ) (i : Fin 3) :
    calibratedScore (fun j => c * m j) a p i =
      c * calibratedScore m a p i := by
  unfold calibratedScore
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem mixture_gap_linear {ι : Type*} [Fintype ι]
    (w a p q : ι → ℝ) (theta : ℝ) :
    mixtureGap w a p q theta =
      (∑ h, w h * channelSlope (a h) (p h) (q h)) * theta +
        ∑ h, w h * channelIntercept (a h) (p h) (q h) := by
  unfold mixtureGap channelGap
  simp_rw [mul_add, ← mul_assoc]
  rw [Finset.sum_add_distrib, Finset.sum_mul]

theorem hybrid_gap_formula (k f g a : ℝ) (p : Fin 3 → ℝ)
    (hk : 0 < k) (hf : 0 ≤ f) :
    calibratedScore (masses k (Real.exp (-(k * f))) g) a p 0 -
      calibratedScore (masses k (Real.exp (-(k * f))) g) a p 1 =
      (g * totalMass k (Real.exp (-(k * f)))) *
        channelGap a (p 0) (p 1) (tiltContrast k f) := by
  have hz : 0 < Real.exp (-(k * f)) := Real.exp_pos _
  have hz1 : Real.exp (-(k * f)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    nlinarith
  have hZ := (mass_positive k (Real.exp (-(k * f))) hk hz hz1).2.2
  rw [normalized_mass_formula k (Real.exp (-(k * f))) g (ne_of_gt hZ)]
  rw [score_scaling, score_scaling]
  rw [← mul_sub]
  rw [(calibrated_gap_formula a _ p).1]
  rw [contrast_from_mass k f hk hf]

theorem hybrid_gap_formula_second (k f g a : ℝ) (p : Fin 3 → ℝ)
    (hk : 0 < k) (hf : 0 ≤ f) :
    calibratedScore (masses k (Real.exp (-(k * f))) g) a p 0 -
      calibratedScore (masses k (Real.exp (-(k * f))) g) a p 2 =
      (g * totalMass k (Real.exp (-(k * f)))) *
        channelGap a (p 0) (p 2) (tiltContrast k f) := by
  have hz : 0 < Real.exp (-(k * f)) := Real.exp_pos _
  have hz1 : Real.exp (-(k * f)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    nlinarith
  have hZ := (mass_positive k (Real.exp (-(k * f))) hk hz hz1).2.2
  rw [normalized_mass_formula k (Real.exp (-(k * f))) g (ne_of_gt hZ)]
  rw [score_scaling, score_scaling]
  rw [← mul_sub]
  rw [(calibrated_gap_formula a _ p).2]
  rw [contrast_from_mass k f hk hf]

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
  have hk0 : 0 < k := by linarith
  have hz : 0 < Real.exp (-(k * f)) := Real.exp_pos _
  have hz1 : Real.exp (-(k * f)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    nlinarith
  have hZ : 0 < g * totalMass k (Real.exp (-(k * f))) :=
    mul_pos hg (mass_positive k (Real.exp (-(k * f))) hk0 hz hz1).2.2
  have hgap1 : 0 < channelGap a (p 0) (p 1) (mscContrast f) := by
    rw [← (calibrated_gap_formula a (mscContrast f) p).1]
    linarith
  have hgap2 : 0 < channelGap a (p 0) (p 2) (mscContrast f) := by
    rw [← (calibrated_gap_formula a (mscContrast f) p).2]
    linarith
  have hprod1 := mul_pos hZ
    (hybrid_preserves_support k f a (p 0) (p 1) hk hf ha ha1 (hp 0) (hp 1) hgap1)
  have hprod2 := mul_pos hZ
    (hybrid_preserves_support k f a (p 0) (p 2) hk hf ha ha1 (hp 0) (hp 2) hgap2)
  rw [← hybrid_gap_formula k f g a p hk0 hf] at hprod1
  rw [← hybrid_gap_formula_second k f g a p hk0 hf] at hprod2
  constructor <;> linarith

theorem affine_threshold (C D theta : ℝ) (hC : 0 < C) :
    0 < C * theta + D ↔ -D / C < theta := by
  rw [div_lt_iff₀ hC]
  constructor <;> intro h <;> nlinarith

theorem affine_zero_slope (C D theta : ℝ) (hC : C = 0) :
    0 < C * theta + D ↔ 0 < D := by
  simp [hC]

theorem exact_threshold (a p q theta : ℝ) (hC : 0 < channelSlope a p q) :
    0 < channelGap a p q theta ↔
      -channelIntercept a p q / channelSlope a p q < theta := by
  exact affine_threshold _ _ _ hC

theorem zero_slope_threshold (a p q theta : ℝ) (hC : channelSlope a p q = 0) :
    0 < channelGap a p q theta ↔ 0 < channelIntercept a p q := by
  simp [channelGap, hC]

end HybridConsistency
