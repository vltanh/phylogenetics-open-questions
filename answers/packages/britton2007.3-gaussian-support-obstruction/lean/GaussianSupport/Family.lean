import GaussianSupport.FamilyDefs
import GaussianSupport.Robust

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace GaussianSupport

theorem family_cfn_bridge (a q x : ℝ) (ha : a ^ 2 = q) (t : Topology) (p : Pattern) :
    cfnProbability a x t p = familyProbability t q x p := by
  have ha4 : a ^ 4 = q ^ 2 := by
    calc
      a ^ 4 = (a ^ 2) ^ 2 := by ring
      _ = q ^ 2 := by rw [ha]
  fin_cases t <;> fin_cases p <;>
    norm_num [cfnProbability, patterns, rawCFN, transition, familyProbability,
      familyA, familyB, familyC, familyD] <;>
    ring_nf <;> simp only [ha, ha4] <;> ring

theorem family_pendant_exists (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ a ^ 2 = q := by
  refine ⟨Real.sqrt q, Real.sqrt_pos.mpr hq₀, ?_, Real.sq_sqrt hq₀.le⟩
  have hs := Real.sq_sqrt hq₀.le
  have hn := Real.sqrt_nonneg q
  nlinarith

theorem family_probability_sum (t : Topology) (q x : ℝ) :
    ∑ p : Pattern, familyProbability t q x p = 1 := by
  fin_cases t <;> norm_num [familyProbability, familyA, familyB, familyC, familyD,
    Fin.sum_univ_succ] <;> ring

theorem family_probability_positive (t : Topology) (q x : ℝ)
    (hq₀ : 0 < q) (hq₁ : q < 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) (p : Pattern) :
    0 < familyProbability t q x p := by
  have hc : 0 < (1 - q) ^ 2 := pow_pos (by linarith) 2
  have hd : 0 < 1 - q ^ 2 := by nlinarith [mul_pos (by linarith : 0 < 1 - q)
                                               (by linarith : 0 < 1 + q)]
  have hqx : 0 ≤ q * x := mul_nonneg hq₀.le hx.1
  have hqx' : q * x ≤ q := by nlinarith [mul_nonneg hq₀.le (show 0 ≤ 1 - x by linarith [hx.2])]
  fin_cases t <;> fin_cases p <;>
    norm_num [familyProbability, familyA, familyB, familyC, familyD, abs_of_pos hq₀] <;> nlinarith

theorem family_likelihood_factor (t : Topology) (q x : ℝ) :
    familyDataLikelihood t q x =
      (familyD q ^ 24 / 16 ^ 50) * familyRawLikelihood t q x := by
  fin_cases t <;>
    norm_num [familyDataLikelihood, familyProbability, counts, Fin.prod_univ_succ,
      familyRawLikelihood] <;> ring

theorem kernel_factor (s : ℕ) (A c x : ℝ) (hA : A ≠ 0) :
    (A + c * x) ^ 10 * (A - c * x) ^ s =
      A ^ (10 + s) * gKernel s (c / A) x := by
  have hp : A * (1 + (c / A) * x) = A + c * x := by field_simp [hA] <;> ring
  have hm : A * (1 - (c / A) * x) = A - c * x := by field_simp [hA] <;> ring
  rw [← hp, ← hm, mul_pow, mul_pow]
  simp only [gKernel, pow_add]
  ring

theorem family_normalization (t : Topology) (q x : ℝ) (hA : familyA q ≠ 0) :
    familyDataLikelihood t q x =
      familyScale q * normalizedFamilyLikelihood t (familyParameter q) x := by
  have hC : familyC q = familyA q - familyB q := by
    dsimp [familyC, familyA, familyB]; ring
  have hratio : 1 - familyParameter q = familyC q / familyA q := by
    rw [hC]
    dsimp [familyParameter]
    field_simp [hA] <;> ring
  have hpower : familyA q ^ 18 * (familyC q / familyA q) ^ 4 =
      familyA q ^ 14 * familyC q ^ 4 := by
    field_simp [hA] <;> ring
  rw [family_likelihood_factor]
  fin_cases t
  · change (familyD q ^ 24 / 16 ^ 50) *
      ((familyA q + familyB q * x) ^ 10 *
        (familyA q - familyB q * x) ^ 8 * familyC q ^ 8) =
      familyScale q * gKernel 8 (familyParameter q) x
    rw [kernel_factor 8 _ _ _ hA]
    dsimp [familyScale, familyParameter]
    norm_num
    ring
  · change (familyD q ^ 24 / 16 ^ 50) *
      ((familyA q + familyB q * x) ^ 10 *
        (familyA q - familyB q * x) ^ 4 * familyC q ^ 12) =
      familyScale q * ((1 - familyParameter q) ^ 4 * gKernel 4 (familyParameter q) x)
    rw [kernel_factor 4 _ _ _ hA, hratio]
    dsimp [familyScale, familyParameter] at *
    norm_num at *
    calc
      _ = (familyD q ^ 24 / 16 ^ 50) *
          (familyA q ^ 14 * familyC q ^ 4) * familyC q ^ 8 *
          gKernel 4 (familyB q / familyA q) x := by ring
      _ = _ := by rw [← hpower]; ring
  · change (familyD q ^ 24 / 16 ^ 50) *
      ((familyA q + familyB q * x) ^ 10 *
        (familyA q - familyB q * x) ^ 4 * familyC q ^ 12) =
      familyScale q * ((1 - familyParameter q) ^ 4 * gKernel 4 (familyParameter q) x)
    rw [kernel_factor 4 _ _ _ hA, hratio]
    dsimp [familyScale, familyParameter] at *
    norm_num at *
    calc
      _ = (familyD q ^ 24 / 16 ^ 50) *
          (familyA q ^ 14 * familyC q ^ 4) * familyC q ^ 8 *
          gKernel 4 (familyB q / familyA q) x := by ring
      _ = _ := by rw [← hpower]; ring

theorem family_scale_positive (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) :
    0 < familyScale q := by
  have hA : 0 < familyA q := by dsimp [familyA]; positivity
  have hC : 0 < familyC q := by
    dsimp [familyC]; exact pow_pos (by linarith) 2
  have hD : 0 < familyD q := by
    dsimp [familyD]
    nlinarith [mul_pos (by linarith : 0 < 1 - q) (by linarith : 0 < 1 + q)]
  unfold familyScale
  positivity

theorem family_parameter_range (q : ℝ) (hq₀ : (3 : ℝ) / 17 ≤ q) (hq₁ : q < 1) :
    (51 : ℝ) / 100 ≤ familyParameter q ∧ familyParameter q < 1 := by
  have hqp : 0 < q := by linarith
  have hA : 0 < familyA q := by dsimp [familyA]; positivity
  constructor
  · apply (le_div_iff₀ hA).mpr
    dsimp [familyA, familyB]
    have hprod : 0 ≤ (q - 3 / 17) * (17 / 3 - q) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  · apply (div_lt_one hA).mpr
    dsimp [familyA, familyB]
    have hsq : 0 < (1 - q) ^ 2 := pow_pos (by linarith) 2
    nlinarith

theorem kernel_pointwise_dominance {v x : ℝ} (hv₀ : 0 < v) (hv₁ : v < 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (1 - v) ^ 4 * gKernel 4 v x ≤ gKernel 8 v x := by
  have hb : 0 ≤ 1 - v := by linarith
  have hbase : 1 - v ≤ 1 - v * x := by
    nlinarith [mul_nonneg hv₀.le (show 0 ≤ 1 - x by linarith [hx.2])]
  have hpow := pow_le_pow_left₀ hb hbase 4
  have hker := kernel_positive (s := 4) hv₀.le hv₁ hx
  have h := mul_le_mul_of_nonneg_right hpow hker.le
  convert h using 1 <;> dsimp [gKernel] <;> ring

theorem kernel_pointwise_strict {v x : ℝ} (hv₀ : 0 < v) (hv₁ : v < 1)
    (hx₀ : 0 ≤ x) (hx₁ : x < 1) :
    (1 - v) ^ 4 * gKernel 4 v x < gKernel 8 v x := by
  have hb : 0 ≤ 1 - v := by linarith
  have hbase : 1 - v < 1 - v * x := by
    nlinarith [mul_pos hv₀ (show 0 < 1 - x by linarith)]
  have hpow := pow_lt_pow_left₀ hbase hb (by norm_num : (4 : ℕ) ≠ 0)
  have hker := kernel_positive (s := 4) hv₀.le hv₁ ⟨hx₀, hx₁.le⟩
  have h := mul_lt_mul_of_pos_right hpow hker
  convert h using 1 <;> dsimp [gKernel] <;> ring

theorem robust_same_unique_best {v : ℝ} (hv₀ : 51 / 100 ≤ v) (hv₁ : v < 1) :
    (1 - v) ^ 4 * k4 < k8 ∧ (1 - v) ^ 4 * gMass 4 v < gMass 8 v := by
  have hv : 0 < v := by linarith
  constructor
  · obtain ⟨hm, he, _⟩ := kernel4_peak hv₀ hv₁
    have hs := kernel_pointwise_strict hv hv₁ hm.1.le hm.2
    rw [he] at hs
    exact hs.trans_le ((kernel8_peak hv₀ hv₁).2.2 _ ⟨hm.1.le, hm.2.le⟩)
  · have hc : Continuous (fun x : ℝ => gKernel 8 v x - (1 - v) ^ 4 * gKernel 4 v x) := by
      unfold gKernel; fun_prop
    have hp : 0 < ∫ x in (0 : ℝ)..1, gKernel 8 v x - (1 - v) ^ 4 * gKernel 4 v x := by
      refine intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1)
        hc.continuousOn ?_ ?_
      · intro x hx
        exact sub_nonneg.mpr (kernel_pointwise_dominance hv hv₁ ⟨hx.1.le, hx.2⟩)
      · exact ⟨0, by norm_num,
          sub_pos.mpr (kernel_pointwise_strict hv hv₁ (by norm_num) (by norm_num))⟩
    have hc₈ : Continuous (gKernel 8 v) := by unfold gKernel; fun_prop
    have hc₄ : Continuous (fun x : ℝ => (1 - v) ^ 4 * gKernel 4 v x) := by
      unfold gKernel; fun_prop
    rw [intervalIntegral.integral_sub (hc₈.intervalIntegrable 0 1) (hc₄.intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul] at hp
    exact sub_pos.mp hp

/-- A continuum of genuine CFN models with the same observed 50-site data. -/
theorem continuum_support_reversal (q : ℝ) (hq₀ : (3 : ℝ) / 17 ≤ q) (hq₁ : q < 1) :
    robustPosterior (familyParameter q) < robustProfile (familyParameter q) := by
  obtain ⟨hv₀, hv₁⟩ := family_parameter_range q hq₀ hq₁
  exact robust_support_reversal hv₀ hv₁

theorem continuum_same_unique_best (q : ℝ) (hq₀ : (3 : ℝ) / 17 ≤ q) (hq₁ : q < 1) :
    (1 - familyParameter q) ^ 4 * k4 < k8 ∧
    (1 - familyParameter q) ^ 4 * gMass 4 (familyParameter q) <
      gMass 8 (familyParameter q) := by
  obtain ⟨hv₀, hv₁⟩ := family_parameter_range q hq₀ hq₁
  exact robust_same_unique_best hv₀ hv₁

end GaussianSupport
