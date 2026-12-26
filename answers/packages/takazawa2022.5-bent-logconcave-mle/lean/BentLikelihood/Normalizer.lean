import BentLikelihood.Defs

noncomputable section
open Set MeasureTheory
namespace BentLikelihood

theorem integrand_continuous (δ q d : ℝ) : Continuous (branchIntegrand δ q d) := by
  unfold branchIntegrand slopePlus slopeMinus
  fun_prop

theorem mass_continuous (δ q : ℝ) : Continuous (branchMass δ q) := by
  have h : ContDiff ℝ 1 (fun z : ℝ × ℝ => branchIntegrand δ q z.1 z.2) := by
    unfold branchIntegrand slopePlus slopeMinus
    fun_prop
  exact h.parametric_intervalIntegral.continuous

theorem mass_zero (δ q : ℝ) : branchMass δ q 0 = 2 := by
  norm_num [branchMass, branchIntegrand]

theorem mass_pos (δ q d : ℝ) : 0 < branchMass δ q d := by
  apply intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1)
    (integrand_continuous δ q d).continuousOn
  · intro t ht
    exact (add_pos (Real.exp_pos _) (Real.exp_pos _)).le
  · exact ⟨0, by simp, add_pos (Real.exp_pos _) (Real.exp_pos _)⟩

theorem integral_affine (A B : ℝ) :
    (∫ t in (0 : ℝ)..1, A + B * t) = A + B / 2 := by
  erw [intervalIntegral.integral_add (continuous_const.intervalIntegrable 0 1 : IntervalIntegrable (fun _ : ℝ => A) volume 0 1)
    ((continuous_const.mul continuous_id).intervalIntegrable 0 1 : IntervalIntegrable (fun t : ℝ => B * t) volume 0 1),
    intervalIntegral.integral_const_mul, integral_id]
  simp [div_eq_mul_inv]

theorem mass_linear_lower (δ q d : ℝ) :
    2 - (δ + 2 * q) * d ≤ branchMass δ q d := by
  have hpoly : (∫ t in (0 : ℝ)..1, 2 + (-2 * δ - 2 * q) * d + (2 * δ * d) * t) =
      2 - (δ + 2 * q) * d := by rw [integral_affine]; ring
  rw [← hpoly]
  apply intervalIntegral.integral_mono_on (by norm_num)
    ((by fun_prop : Continuous (fun t : ℝ => 2 + (-2 * δ - 2 * q) * d + (2 * δ * d) * t)).intervalIntegrable 0 1) ((integrand_continuous δ q d).intervalIntegrable 0 1)
  intro t ht
  have h₁ := Real.add_one_le_exp (slopePlus δ q t * d)
  have h₂ := Real.add_one_le_exp (slopeMinus δ q t * d)
  unfold branchIntegrand slopePlus slopeMinus at *
  nlinarith

theorem slope_bounds {δ q t : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hq : -1 ≤ q) (hq' : q ≤ 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    |slopePlus δ q t| ≤ 2 ∧ |slopeMinus δ q t| ≤ 2 := by
  have h₁ := mul_nonneg hδ ht.1
  have h₂ := mul_nonneg hδ (sub_nonneg.mpr ht.2)
  have h₃ := mul_nonneg (sub_nonneg.mpr hδ') ht.1
  have h₄ := mul_nonneg (sub_nonneg.mpr hδ') (sub_nonneg.mpr ht.2)
  constructor <;> rw [abs_le] <;> simp only [slopePlus, slopeMinus] <;> constructor <;> nlinarith

theorem exp_quadratic_upper {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hx)).2
  linarith

theorem mass_quadratic_upper {δ q d : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hq : -1 ≤ q) (hq' : q ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ 1 / 2) :
    branchMass δ q d ≤ 2 - (δ + 2 * q) * d + 8 * d ^ 2 := by
  have hpoly : (∫ t in (0 : ℝ)..1,
      2 + (-2 * δ - 2 * q) * d + 8 * d ^ 2 + (2 * δ * d) * t) =
      2 - (δ + 2 * q) * d + 8 * d ^ 2 := by rw [integral_affine]; ring
  rw [← hpoly]
  apply intervalIntegral.integral_mono_on (by norm_num)
    ((integrand_continuous δ q d).intervalIntegrable 0 1)
    ((by fun_prop : Continuous (fun t : ℝ => 2 + (-2 * δ - 2 * q) * d + 8 * d ^ 2 + (2 * δ * d) * t)).intervalIntegrable 0 1)
  intro t ht
  obtain ⟨hp, hm⟩ := slope_bounds hδ hδ' hq hq' ht
  have hap : |slopePlus δ q t * d| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hd]
    nlinarith
  have ham : |slopeMinus δ q t * d| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hd]
    nlinarith
  have hsp : (slopePlus δ q t * d) ^ 2 ≤ 4 * d ^ 2 := by
    have hh : (slopePlus δ q t) ^ 2 ≤ 4 := by
      obtain ⟨hlo, hhi⟩ := abs_le.mp hp
      nlinarith [mul_nonneg (by linarith : 0 ≤ 2 - slopePlus δ q t) (by linarith : 0 ≤ slopePlus δ q t + 2)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sq_nonneg d)]
  have hsm : (slopeMinus δ q t * d) ^ 2 ≤ 4 * d ^ 2 := by
    have hh : (slopeMinus δ q t) ^ 2 ≤ 4 := by
      obtain ⟨hlo, hhi⟩ := abs_le.mp hm
      nlinarith [mul_nonneg (by linarith : 0 ≤ 2 - slopeMinus δ q t) (by linarith : 0 ≤ slopeMinus δ q t + 2)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sq_nonneg d)]
  have he₁ := exp_quadratic_upper hap
  have he₂ := exp_quadratic_upper ham
  unfold branchIntegrand slopePlus slopeMinus at *
  nlinarith

theorem explicit_improvement {δ q : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (hq : -1 < q) (hq' : q < 1) (hη : 0 < δ + 2 * q) :
    0 < (δ + 2 * q) / 16 ∧
      branchMass δ q ((δ + 2 * q) / 16) < 2 := by
  have hd : 0 < (δ + 2 * q) / 16 := by positivity
  have hd' : (δ + 2 * q) / 16 ≤ 1 / 2 := by linarith
  have h := mass_quadratic_upper hδ hδ'.le hq.le hq'.le hd.le hd'
  have hsq : 0 < (δ + 2 * q) ^ 2 := sq_pos_of_pos hη
  constructor
  · exact hd
  · nlinarith

theorem mass_strictConvex {δ q : ℝ} (hq : q < 1) :
    StrictConvexOn ℝ univ (branchMass δ q) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hpoint : ∀ t, branchIntegrand δ q (a * x + b * y) t ≤
      a * branchIntegrand δ q x t + b * branchIntegrand δ q y t := by
    intro t
    have h₁ := convexOn_exp.2 (mem_univ (slopePlus δ q t * x))
      (mem_univ (slopePlus δ q t * y)) ha.le hb.le hab
    have h₂ := convexOn_exp.2 (mem_univ (slopeMinus δ q t * x))
      (mem_univ (slopeMinus δ q t * y)) ha.le hb.le hab
    simp only [smul_eq_mul] at h₁ h₂
    have e₁ : a * (slopePlus δ q t * x) + b * (slopePlus δ q t * y) =
        slopePlus δ q t * (a * x + b * y) := by ring
    have e₂ : a * (slopeMinus δ q t * x) + b * (slopeMinus δ q t * y) =
        slopeMinus δ q t * (a * x + b * y) := by ring
    rw [e₁] at h₁
    rw [e₂] at h₂
    unfold branchIntegrand
    nlinarith
  have hstrict : branchIntegrand δ q (a * x + b * y) 1 <
      a * branchIntegrand δ q x 1 + b * branchIntegrand δ q y 1 := by
    have hc : slopePlus δ q 1 ≠ 0 := by unfold slopePlus; linarith
    have hne : slopePlus δ q 1 * x ≠ slopePlus δ q 1 * y :=
      fun h => hxy (mul_left_cancel₀ hc h)
    have h₁ := strictConvexOn_exp.2 (mem_univ (slopePlus δ q 1 * x))
      (mem_univ (slopePlus δ q 1 * y)) hne ha hb hab
    have h₂ := convexOn_exp.2 (mem_univ (slopeMinus δ q 1 * x))
      (mem_univ (slopeMinus δ q 1 * y)) ha.le hb.le hab
    simp only [smul_eq_mul] at h₁ h₂
    have e₁ : a * (slopePlus δ q 1 * x) + b * (slopePlus δ q 1 * y) =
        slopePlus δ q 1 * (a * x + b * y) := by ring
    have e₂ : a * (slopeMinus δ q 1 * x) + b * (slopeMinus δ q 1 * y) =
        slopeMinus δ q 1 * (a * x + b * y) := by ring
    rw [e₁] at h₁
    rw [e₂] at h₂
    unfold branchIntegrand
    nlinarith
  have hint := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num : (0 : ℝ) < 1) (integrand_continuous δ q (a * x + b * y)).continuousOn
    (((integrand_continuous δ q x).const_mul a).add
      ((integrand_continuous δ q y).const_mul b)).continuousOn
    (fun t _ => hpoint t) ⟨1, by simp, hstrict⟩
  simp only [Pi.add_apply] at hint
  rw [intervalIntegral.integral_add (((integrand_continuous δ q x).const_mul a).intervalIntegrable 0 1)
    (((integrand_continuous δ q y).const_mul b).intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint
  simpa only [branchMass, smul_eq_mul] using hint

theorem mass_coercive_lower {δ q d : ℝ} (hδ : 0 ≤ δ)
    (hq : -1 < q) (hq' : q < 1) (hd : 0 ≤ d) :
    ((1 - q) / (2 * (1 + δ))) * (1 + ((1 - q) / 2) * d) ≤ branchMass δ q d := by
  let L : ℝ := (1 - q) / (2 * (1 + δ))
  let A : ℝ := (1 - q) / 2
  have hden : 0 < 2 * (1 + δ) := by positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have hL' : L ≤ 1 := by
    dsimp [L]
    apply (div_le_iff₀ hden).2
    linarith
  have hrel : (1 + δ) * L = (1 - q) / 2 := by
    dsimp [L]
    field_simp [ne_of_gt (by linarith : 0 < 1 + δ)] <;> ring
  have hinter : (∫ t in (1 - L)..1, 1 + A * d) ≤
      ∫ t in (1 - L)..1, branchIntegrand δ q d t := by
    apply intervalIntegral.integral_mono_on (by linarith) (continuous_const.intervalIntegrable (1-L) 1)
      ((integrand_continuous δ q d).intervalIntegrable (1-L) 1)
    intro t ht
    have hslope : A ≤ slopePlus δ q t := by
      have hh := mul_le_mul_of_nonneg_left ht.1 (by linarith : 0 ≤ 1 + δ)
      unfold slopePlus A
      nlinarith
    have hh := Real.add_one_le_exp (slopePlus δ q t * d)
    have he := Real.exp_nonneg (slopeMinus δ q t * d)
    have hmul := mul_le_mul_of_nonneg_right hslope hd
    unfold branchIntegrand
    linarith
  have hsub : (∫ t in (1 - L)..1, branchIntegrand δ q d t) ≤ branchMass δ q d := by
    apply intervalIntegral.integral_mono_interval (by linarith : 0 ≤ 1 - L)
      (by linarith) le_rfl
    · exact Filter.Eventually.of_forall (fun t =>
        add_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
    · exact ((integrand_continuous δ q d).intervalIntegrable 0 1)
  have := hinter.trans hsub
  simp [intervalIntegral.integral_const, smul_eq_mul, L, A] at this
  nlinarith

theorem branch_min_exists_unique {δ q : ℝ} (hδ : 0 ≤ δ)
    (hq : -1 < q) (hq' : q < 1) :
    ∃! d, d ∈ Ici (0 : ℝ) ∧ IsMinOn (branchMass δ q) (Ici 0) d := by
  let L : ℝ := (1 - q) / (2 * (1 + δ))
  let A : ℝ := (1 - q) / 2
  let R : ℝ := 4 / (L * A)
  have hL : 0 < L := by dsimp [L]; positivity
  have hA : 0 < A := by dsimp [A]; linarith
  have hR : 0 < R := by dsimp [R]; positivity
  have hRmul : L * A * R = 4 := by dsimp [R]; field_simp [ne_of_gt hL, ne_of_gt hA]
  obtain ⟨d, hd, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hR.le) (mass_continuous δ q).continuousOn
  have hmin0 : branchMass δ q d ≤ 2 := by
    simpa [mass_zero] using hmin (show (0 : ℝ) ∈ Icc 0 R from ⟨le_rfl, hR.le⟩)
  have hglobal : IsMinOn (branchMass δ q) (Ici 0) d := by
    intro x hx
    change branchMass δ q d ≤ branchMass δ q x
    by_cases hxR : x ≤ R
    · exact hmin ⟨hx, hxR⟩
    · have hxR' : R ≤ x := (lt_of_not_ge hxR).le
      have hbound := mass_coercive_lower hδ hq hq' hx
      change L * (1 + A * x) ≤ branchMass δ q x at hbound
      have hprod := mul_le_mul_of_nonneg_left hxR' (mul_pos hL hA).le
      nlinarith
  refine ⟨d, ⟨hd.1, hglobal⟩, ?_⟩
  intro e he
  have hstrict : StrictConvexOn ℝ (Ici 0) (branchMass δ q) :=
    (mass_strictConvex (δ := δ) hq').subset (subset_univ _) (convex_Ici 0)
  exact hstrict.eq_of_isMinOn he.2 hglobal he.1 hd.1

theorem branch_zero_min_iff {δ q : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (hq : -1 < q) (hq' : q < 1) :
    IsMinOn (branchMass δ q) (Ici 0) 0 ↔ δ + 2 * q ≤ 0 := by
  constructor
  · intro hmin
    by_contra h
    obtain ⟨hd, himp⟩ := explicit_improvement hδ hδ' hq hq' (lt_of_not_ge h)
    have hbad := hmin hd.le
    change branchMass δ q 0 ≤ branchMass δ q ((δ + 2 * q) / 16) at hbad
    rw [mass_zero] at hbad
    linarith
  · intro hη x hx
    change branchMass δ q 0 ≤ branchMass δ q x
    rw [mass_zero]
    have hprod := mul_nonpos_of_nonpos_of_nonneg hη hx
    linarith [mass_linear_lower δ q x]

theorem branch_positive_min {δ q : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (hq : -1 < q) (hq' : q < 1) (hη : 0 < δ + 2 * q) :
    ∃ d, 0 < d ∧ IsMinOn (branchMass δ q) (Ici 0) d ∧
      branchMass δ q d < 2 := by
  obtain ⟨d, ⟨hd, hmin⟩, huniq⟩ := branch_min_exists_unique hδ hq hq'
  obtain ⟨he, himp⟩ := explicit_improvement hδ hδ' hq hq' hη
  have hdval := (hmin he.le).trans_lt himp
  have hdp : 0 < d := by
    by_contra h
    have heq : d = 0 := le_antisymm (le_of_not_gt h) hd
    rw [heq, mass_zero] at hdval
    linarith
  exact ⟨d, hdp, hmin, hdval⟩

theorem orientation_strict {δ q d : ℝ} (hq : 0 < q) (hd : 0 < d) :
    branchMass δ q d < branchMass δ (-q) d := by
  have hpt : ∀ t, branchIntegrand δ q d t < branchIntegrand δ (-q) d t := by
    intro t
    have hp : slopePlus δ q t * d < slopePlus δ (-q) t * d := by
      unfold slopePlus
      nlinarith [mul_pos hq hd]
    have hm : slopeMinus δ q t * d < slopeMinus δ (-q) t * d := by
      unfold slopeMinus
      nlinarith [mul_pos hq hd]
    exact add_lt_add (Real.exp_lt_exp.mpr hp) (Real.exp_lt_exp.mpr hm)
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num) (integrand_continuous δ q d).continuousOn
    (integrand_continuous δ (-q) d).continuousOn
    (fun t _ => (hpt t).le) ⟨0, by simp, hpt 0⟩

end BentLikelihood
