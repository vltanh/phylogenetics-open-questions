import Mathlib

noncomputable section
open Set MeasureTheory
namespace BentLikelihoodChallenge

/- Standalone proofs of the Challenge statements. -/

/- Canonical module: Defs.lean -/
def BendPair (κ a b : ℝ) : Prop := κ * a + b ≤ 0 ∨ a + κ * b ≤ 0

def BentFamily {ι : Type*} (κ : ℝ) (S : ι → Set ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ a ∈ S i, ∀ b ∈ S j, BendPair κ a b

def ScaledFamily {ι : Type*} [DecidableEq ι]
    (κ : ℝ) (r : ι) (S : ι → Set ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ a ∈ S i, ∀ b ∈ S j,
    (if i = r then a else κ * a) + (if j = r then b else κ * b) ≤ 0

def SecantBound (κ c x y s t : ℝ) : Prop :=
  c ≥ min ((κ * t * x + s * y) / (κ * t + s))
    ((t * x + κ * s * y) / (t + κ * s))

def slopePlus (δ q t : ℝ) : ℝ := -δ - q + (1 + δ) * t
def slopeMinus (δ q t : ℝ) : ℝ := -δ - q - (1 - δ) * t

def branchIntegrand (δ q d t : ℝ) : ℝ :=
  Real.exp (slopePlus δ q t * d) + Real.exp (slopeMinus δ q t * d)

def branchMass (δ q d : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, branchIntegrand δ q d t

def signedMass (δ q d : ℝ) : ℝ :=
  if 0 ≤ d then branchMass δ q d else branchMass δ (-q) (-d)

def envelopePlus (δ q m d t : ℝ) : ℝ := m + slopePlus δ q t * d
def envelopeMinus (δ q m d t : ℝ) : ℝ := m + slopeMinus δ q t * d

def densityMass (u v : ℝ → ℝ) (remainder : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..1, Real.exp (u t) + Real.exp (v t)) + remainder

/- Every positive-likelihood full density restricts to these profiles on the
two sampled arms. All other ray lengths contribute `remainder ≥ 0`.
The cross-ray condition is imposed at EVERY pair of positive radii, not only
at the observations. Finite concave upper-semicontinuous logs are continuous
on these compact supported intervals. -/
structure TwoArmProfile (κ q m d : ℝ) where
  u : ℝ → ℝ
  v : ℝ → ℝ
  remainder : ℝ
  remainder_nonneg : 0 ≤ remainder
  u_cont : ContinuousOn u (Icc 0 1)
  v_cont : ContinuousOn v (Icc 0 1)
  u_conc : ConcaveOn ℝ (Icc 0 1) u
  v_conc : ConcaveOn ℝ (Icc 0 1) v
  origin : u 0 = v 0
  u_one : u 1 = m + (1 - q) * d
  v_one : v 1 = m - (1 + q) * d
  bend : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1,
    SecantBound κ (u 0) (u s) (v t) s t

def FeasibleHeight (κ q m d : ℝ) : Prop :=
  ∃ P : TwoArmProfile κ q m d, densityMass P.u P.v P.remainder = 1

def LikelihoodOptimal (κ q m d : ℝ) : Prop :=
  FeasibleHeight κ q m d ∧
    ∀ m' d', FeasibleHeight κ q m' d' → m' ≤ m

def RaySecants {ι : Type*} (R : ι → ℝ) (u : ι → ℝ → ℝ) (i : ι) : Set ℝ :=
  {a | ∃ t ∈ Ioc (0 : ℝ) (R i), a = (u i t - u i 0) / t}

def RayShape {ι : Type*} (R : ι → ℝ) (u : ι → ℝ → ℝ) : Prop :=
  (∀ i, ConcaveOn ℝ (Icc (0 : ℝ) (R i)) (u i)) ∧ (∀ i j, u i 0 = u j 0)

def StarBent {ι : Type*} (κ : ℝ) (R : ι → ℝ) (u : ι → ℝ → ℝ) : Prop :=
  RayShape R u ∧ BentFamily κ (RaySecants R u)

def StarScaled {ι : Type*} [DecidableEq ι]
    (κ : ℝ) (r : ι) (R : ι → ℝ) (u : ι → ℝ → ℝ) : Prop :=
  RayShape R u ∧ ScaledFamily κ r (RaySecants R u)

def sourceRadii (i : Fin 3) : ℝ := if i = 2 then 0 else 1

def sourceLogs {κ q m d : ℝ} (P : TwoArmProfile κ q m d) (i : Fin 3) (t : ℝ) : ℝ :=
  if i = 0 then P.u t else if i = 1 then P.v t else P.u 0

def supportedDensity {ι : Type*} (R : ι → ℝ) (u : ι → ℝ → ℝ) (i : ι) (t : ℝ) : ℝ :=
  if t ∈ Icc (0 : ℝ) (R i) then Real.exp (u i t) else 0

/- Canonical module: Orientation.lean -/
theorem secant_bound_iff {κ c x y s t : ℝ} (hκ : 0 < κ)
    (hs : 0 < s) (ht : 0 < t) :
    SecantBound κ c x y s t ↔
      BendPair κ ((x - c) / s) ((y - c) / t) := by
  have h₁ : 0 < κ * t + s := by positivity
  have h₂ : 0 < t + κ * s := by positivity
  have e₁ : (κ * ((x - c) / s) + (y - c) / t) * (s * t) =
      κ * t * x + s * y - c * (κ * t + s) := by
    field_simp [ne_of_gt hs, ne_of_gt ht]
    ring
  have e₂ : (((x - c) / s) + κ * ((y - c) / t)) * (s * t) =
      t * x + κ * s * y - c * (t + κ * s) := by
    field_simp [ne_of_gt hs, ne_of_gt ht]
    ring
  simp only [SecantBound, ge_iff_le, min_le_iff, div_le_iff₀ h₁, div_le_iff₀ h₂,
    BendPair]
  constructor
  · rintro (h | h)
    · left
      apply (mul_le_mul_iff_left₀ (mul_pos hs ht)).mp
      rw [e₁]
      nlinarith
    · right
      apply (mul_le_mul_iff_left₀ (mul_pos hs ht)).mp
      rw [e₂]
      nlinarith
  · rintro (h | h)
    · left
      have := (mul_le_mul_iff_left₀ (mul_pos hs ht)).mpr h
      rw [e₁] at this
      nlinarith
    · right
      have := (mul_le_mul_iff_left₀ (mul_pos hs ht)).mpr h
      rw [e₂] at this
      nlinarith

theorem bend_pair_symm {κ a b : ℝ} (h : BendPair κ a b) : BendPair κ b a := by
  rcases h with h | h
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)

theorem no_two_positive {κ a b : ℝ} (hκ : 0 < κ)
    (h : BendPair κ a b) (ha : 0 < a) : b < 0 := by
  by_contra hb
  have hb' : 0 ≤ b := le_of_not_gt hb
  have hκa : 0 < κ * a := mul_pos hκ ha
  have hκb : 0 ≤ κ * b := mul_nonneg hκ.le hb'
  rcases h with h | h <;> linarith

theorem oriented_pair {κ a b : ℝ} (hκ : 1 ≤ κ) (hb : b ≤ 0)
    (h : BendPair κ a b) : a + κ * b ≤ 0 := by
  rcases h with h | h
  · by_cases ha : a ≤ 0
    · have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ κ) hb
      linarith
    · have h₁ := mul_nonneg (by linarith : 0 ≤ κ - 1) (le_of_not_ge ha)
      have h₂ := mul_nonneg (by linarith : 0 ≤ κ - 1) (neg_nonneg.mpr hb)
      nlinarith
  · exact h

theorem bend_pair_of_sum_nonpos {κ a b : ℝ} (hκ : 1 ≤ κ)
    (h : a + b ≤ 0) : BendPair κ a b := by
  by_cases ha : a ≤ 0
  · left
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ κ - 1) ha
    nlinarith
  · right
    have hb : b ≤ 0 := by linarith
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ κ - 1) hb
    nlinarith

theorem scaled_implies_bent {ι : Type*} [DecidableEq ι]
    {κ : ℝ} {r : ι} {S : ι → Set ℝ} (hκ : 1 ≤ κ)
    (h : ScaledFamily κ r S) : BentFamily κ S := by
  intro i j hij a ha b hb
  have h' := h i j hij a ha b hb
  by_cases hir : i = r
  · have hjr : j ≠ r := by intro h; exact hij (hir.trans h.symm)
    right
    simpa [hir, hjr] using h'
  · by_cases hjr : j = r
    · left
      simpa [hir, hjr] using h'
    · have hsum : a + b ≤ 0 := by
        have hp : 0 < κ := by linarith
        have hh : κ * (a + b) ≤ 0 := by simpa [hir, hjr, mul_add] using h'
        exact (mul_le_mul_iff_right₀ hp).mp (by simpa using hh)
      exact bend_pair_of_sum_nonpos hκ hsum

theorem bent_implies_scaled {ι : Type*} [Nonempty ι] [DecidableEq ι]
    {κ : ℝ} {S : ι → Set ℝ} (hκ : 1 ≤ κ) (h : BentFamily κ S) :
    ∃ r, ScaledFamily κ r S := by
  classical
  have hκp : 0 < κ := by linarith
  by_cases hp : ∃ r a, a ∈ S r ∧ 0 < a
  · obtain ⟨r, a₀, ha₀, ha₀p⟩ := hp
    have hothers : ∀ j, j ≠ r → ∀ b ∈ S j, b ≤ 0 := by
      intro j hj b hb
      exact (no_two_positive hκp (h r j (Ne.symm hj) a₀ ha₀ b hb) ha₀p).le
    refine ⟨r, ?_⟩
    intro i j hij a ha b hb
    by_cases hir : i = r
    · have hjr : j ≠ r := by intro hjr; exact hij (hir.trans hjr.symm)
      simpa [hir, hjr] using oriented_pair hκ (hothers j hjr b hb) (h i j hij a ha b hb)
    · by_cases hjr : j = r
      · have hpair := oriented_pair hκ (hothers i hir a ha)
          (bend_pair_symm (h i j hij a ha b hb))
        simpa [hir, hjr, add_comm] using hpair
      · have hai := hothers i hir a ha
        have hbj := hothers j hjr b hb
        have h₁ := mul_nonpos_of_nonneg_of_nonpos hκp.le hai
        have h₂ := mul_nonpos_of_nonneg_of_nonpos hκp.le hbj
        simpa [hir, hjr] using add_nonpos h₁ h₂
  · have hall : ∀ i a, a ∈ S i → a ≤ 0 := by
      intro i a ha
      by_contra hpos
      exact hp ⟨i, a, ha, lt_of_not_ge hpos⟩
    let r : ι := Classical.choice inferInstance
    refine ⟨r, ?_⟩
    intro i j hij a ha b hb
    have hai := hall i a ha
    have hbj := hall j b hb
    have h₁ : (if i = r then a else κ * a) ≤ 0 := by
      split_ifs <;> first | exact hai | exact mul_nonpos_of_nonneg_of_nonpos hκp.le hai
    have h₂ : (if j = r then b else κ * b) ≤ 0 := by
      split_ifs <;> first | exact hbj | exact mul_nonpos_of_nonneg_of_nonpos hκp.le hbj
    exact add_nonpos h₁ h₂

theorem bent_iff_union_scaled {ι : Type*} [Nonempty ι] [DecidableEq ι]
    {κ : ℝ} {S : ι → Set ℝ} (hκ : 1 ≤ κ) :
    BentFamily κ S ↔ ∃ r, ScaledFamily κ r S :=
  ⟨bent_implies_scaled hκ, fun ⟨_, h⟩ => scaled_implies_bent hκ h⟩

theorem pair_midpoint_counterexample {κ : ℝ} (hκ : 1 < κ) :
    BendPair κ κ (-1) ∧ BendPair κ (-1) κ ∧
      ¬ BendPair κ ((κ - 1) / 2) ((κ - 1) / 2) := by
  refine ⟨Or.inr (by simp), Or.inl (by simp), ?_⟩
  have hpos : 0 < (κ - 1) / 2 := by linarith
  have hmul : 0 < κ * ((κ - 1) / 2) := mul_pos (by linarith) hpos
  rintro (h | h) <;> linarith

/- Canonical module: Normalizer.lean -/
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

/- Canonical module: Profiles.lean -/
theorem affine_concave (A B : ℝ) : ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun t => A + B * t) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  have heq : a * (A + B * x) + b * (A + B * y) = A + B * (a * x + b * y) := by
    linear_combination A * hab
  exact heq.le

theorem envelope_mass (δ q m d : ℝ) :
    densityMass (envelopePlus δ q m d) (envelopeMinus δ q m d) 0 =
      Real.exp m * branchMass δ q d := by
  simp only [densityMass, envelopePlus, envelopeMinus, Real.exp_add, add_zero]
  simp_rw [← mul_add]
  exact intervalIntegral.integral_const_mul _ _

theorem envelope_normalized (δ q d : ℝ) :
    densityMass (envelopePlus δ q (-Real.log (branchMass δ q d)) d)
      (envelopeMinus δ q (-Real.log (branchMass δ q d)) d) 0 = 1 := by
  rw [envelope_mass, Real.exp_neg, Real.exp_log (mass_pos δ q d)]
  exact inv_mul_cancel₀ (ne_of_gt (mass_pos δ q d))

def envelopeProfile {κ δ q m d : ℝ} (hκ : 1 ≤ κ)
    (hrel : (κ + 1) * δ = κ - 1) : TwoArmProfile κ q m d where
  u := envelopePlus δ q m d
  v := envelopeMinus δ q m d
  remainder := 0
  remainder_nonneg := le_rfl
  u_cont := by unfold envelopePlus slopePlus; fun_prop
  v_cont := by unfold envelopeMinus slopeMinus; fun_prop
  u_conc := by
    convert affine_concave (m + (-δ - q) * d) ((1 + δ) * d) using 1 <;>
      ext t <;> simp only [envelopePlus, slopePlus] <;> ring
  v_conc := by
    convert affine_concave (m + (-δ - q) * d) (-(1 - δ) * d) using 1 <;>
      ext t <;> simp only [envelopeMinus, slopeMinus] <;> ring
  origin := by simp [envelopePlus, envelopeMinus, slopePlus, slopeMinus]
  u_one := by simp [envelopePlus, slopePlus] <;> ring_nf <;> simp
  v_one := by simp [envelopeMinus, slopeMinus]; ring
  bend := by
    intro s hs t ht
    apply (secant_bound_iff (by linarith : 0 < κ) hs.1 ht.1).mpr
    right
    have hs0 : s ≠ 0 := ne_of_gt hs.1
    have ht0 : t ≠ 0 := ne_of_gt ht.1
    have hp : (envelopePlus δ q m d s - envelopePlus δ q m d 0) / s = (1 + δ) * d := by
      unfold envelopePlus slopePlus
      field_simp
      ring
    have hm : (envelopeMinus δ q m d t - envelopePlus δ q m d 0) / t = -(1 - δ) * d := by
      unfold envelopeMinus envelopePlus slopeMinus slopePlus
      field_simp
      ring
    rw [hp, hm]
    have heq : (1 + δ) * d + κ * (-(1 - δ) * d) = 0 := by
      linear_combination d * hrel
    exact heq.le

theorem profile_center_lower {κ δ q m d : ℝ} (hκ : 1 ≤ κ)
    (hrel : (κ + 1) * δ = κ - 1) (hd : 0 ≤ d) (P : TwoArmProfile κ q m d) :
    m + (-δ - q) * d ≤ P.u 0 := by
  have hp := (secant_bound_iff (by linarith : 0 < κ)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)).mp
      (P.bend 1 (by simp) 1 (by simp))
  simp only [div_one, P.u_one, P.v_one, BendPair] at hp
  have hmul := mul_nonneg (by linarith : 0 ≤ κ - 1) hd
  have hsec : (m + (1 - q) * d - P.u 0) + κ * (m - (1 + q) * d - P.u 0) ≤ 0 := by
    rcases hp with hp | hp
    · nlinarith
    · exact hp
  apply (mul_le_mul_iff_right₀ (by linarith : 0 < κ + 1)).mp
  have hrel' := congrArg (fun z : ℝ => z * d) hrel
  nlinarith

theorem profile_envelope_lower {κ δ q m d : ℝ} (hκ : 1 ≤ κ)
    (hrel : (κ + 1) * δ = κ - 1) (hd : 0 ≤ d)
    (P : TwoArmProfile κ q m d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    envelopePlus δ q m d t ≤ P.u t ∧ envelopeMinus δ q m d t ≤ P.v t := by
  have hc := profile_center_lower hκ hrel hd P
  have hu := P.u_conc.2 (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
    (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp) (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hv := P.v_conc.2 (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
    (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp) (sub_nonneg.mpr ht.2) ht.1 (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, P.u_one, P.v_one, ← P.origin] at hu hv
  have hmult := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hc)
  constructor <;> simp only [envelopePlus, envelopeMinus, slopePlus, slopeMinus] <;> nlinarith

theorem profile_mass_lower {κ δ q m d : ℝ} (hκ : 1 ≤ κ)
    (hrel : (κ + 1) * δ = κ - 1) (hd : 0 ≤ d) (P : TwoArmProfile κ q m d) :
    Real.exp m * branchMass δ q d ≤ densityMass P.u P.v P.remainder := by
  have hint : (∫ t in (0 : ℝ)..1,
      Real.exp (envelopePlus δ q m d t) + Real.exp (envelopeMinus δ q m d t)) ≤
      ∫ t in (0 : ℝ)..1, Real.exp (P.u t) + Real.exp (P.v t) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      ((by unfold envelopePlus envelopeMinus slopePlus slopeMinus; fun_prop :
        Continuous (fun t => Real.exp (envelopePlus δ q m d t) +
          Real.exp (envelopeMinus δ q m d t))).intervalIntegrable 0 1)
      (((Real.continuous_exp.comp_continuousOn P.u_cont).add (Real.continuous_exp.comp_continuousOn P.v_cont)).intervalIntegrable_of_Icc (by norm_num))
    intro t ht
    obtain ⟨hu, hv⟩ := profile_envelope_lower hκ hrel hd P ht
    exact add_le_add (Real.exp_le_exp.mpr hu) (Real.exp_le_exp.mpr hv)
  have he := envelope_mass δ q m d
  simp only [densityMass, add_zero] at he
  rw [he] at hint
  unfold densityMass
  exact hint.trans (le_add_of_nonneg_right P.remainder_nonneg)

theorem profile_likelihood_bound {κ δ q m d : ℝ} (hκ : 1 ≤ κ)
    (hrel : (κ + 1) * δ = κ - 1) (hd : 0 ≤ d) (P : TwoArmProfile κ q m d)
    (hnorm : densityMass P.u P.v P.remainder = 1) :
    m ≤ -Real.log (branchMass δ q d) := by
  have h := profile_mass_lower hκ hrel hd P
  rw [hnorm] at h
  have hlog := Real.log_le_log (mul_pos (Real.exp_pos m) (mass_pos δ q d)) h
  rw [Real.log_mul (ne_of_gt (Real.exp_pos m)) (ne_of_gt (mass_pos δ q d)),
    Real.log_exp, Real.log_one] at hlog
  linarith

theorem profile_equality {κ δ q m d : ℝ} (hκ : 1 ≤ κ)
    (hrel : (κ + 1) * δ = κ - 1) (hd : 0 ≤ d) (P : TwoArmProfile κ q m d)
    (hnorm : densityMass P.u P.v P.remainder = 1)
    (hm : m = -Real.log (branchMass δ q d)) :
    P.remainder = 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, P.u t = envelopePlus δ q m d t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, P.v t = envelopeMinus δ q m d t) := by
  have he : (∫ t in (0 : ℝ)..1,
      Real.exp (envelopePlus δ q m d t) + Real.exp (envelopeMinus δ q m d t)) = 1 := by
    have := envelope_normalized δ q d
    simpa only [densityMass, add_zero, ← hm] using this
  have hle : ∀ t ∈ Icc (0 : ℝ) 1,
      Real.exp (envelopePlus δ q m d t) + Real.exp (envelopeMinus δ q m d t) ≤
      Real.exp (P.u t) + Real.exp (P.v t) := by
    intro t ht
    obtain ⟨hu, hv⟩ := profile_envelope_lower hκ hrel hd P ht
    exact add_le_add (Real.exp_le_exp.mpr hu) (Real.exp_le_exp.mpr hv)
  have hEq : ∀ t ∈ Icc (0 : ℝ) 1,
      P.u t = envelopePlus δ q m d t ∧ P.v t = envelopeMinus δ q m d t := by
    intro t ht
    obtain ⟨hu, hv⟩ := profile_envelope_lower hκ hrel hd P ht
    by_contra hne
    have hstrict : Real.exp (envelopePlus δ q m d t) + Real.exp (envelopeMinus δ q m d t) <
        Real.exp (P.u t) + Real.exp (P.v t) := by
      by_cases hue : P.u t = envelopePlus δ q m d t
      · have hvne : P.v t ≠ envelopeMinus δ q m d t := by tauto
        exact add_lt_add_of_le_of_lt (Real.exp_le_exp.mpr hu)
          (Real.exp_lt_exp.mpr (lt_of_le_of_ne hv (Ne.symm hvne)))
      · exact add_lt_add_of_lt_of_le
          (Real.exp_lt_exp.mpr (lt_of_le_of_ne hu (Ne.symm hue))) (Real.exp_le_exp.mpr hv)
    have hInt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by norm_num : (0 : ℝ) < 1)
      (by unfold envelopePlus envelopeMinus slopePlus slopeMinus; fun_prop)
      ((Real.continuous_exp.comp_continuousOn P.u_cont).add (Real.continuous_exp.comp_continuousOn P.v_cont))
      (fun t ht => hle t ⟨ht.1.le, ht.2⟩) ⟨t, ht, hstrict⟩
    rw [he] at hInt
    unfold densityMass at hnorm
    simp only [Pi.add_apply, Function.comp_apply] at hInt
    linarith [P.remainder_nonneg]
  have hIntEq : (∫ t in (0 : ℝ)..1, Real.exp (P.u t) + Real.exp (P.v t)) = 1 := by
    calc
      _ = ∫ t in (0 : ℝ)..1,
          Real.exp (envelopePlus δ q m d t) + Real.exp (envelopeMinus δ q m d t) := by
        apply intervalIntegral.integral_congr
        intro t ht
        have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa using ht
        simp only [(hEq t ht').1, (hEq t ht').2]
      _ = 1 := he
  have hrem : P.remainder = 0 := by
    unfold densityMass at hnorm
    rw [hIntEq] at hnorm
    linarith
  exact ⟨hrem, fun t ht => (hEq t ht).1, fun t ht => (hEq t ht).2⟩

def swapProfile {κ q m d : ℝ} (hκ : 0 < κ) (P : TwoArmProfile κ q m d) :
    TwoArmProfile κ (-q) m (-d) where
  u := P.v
  v := P.u
  remainder := P.remainder
  remainder_nonneg := P.remainder_nonneg
  u_cont := P.v_cont
  v_cont := P.u_cont
  u_conc := P.v_conc
  v_conc := P.u_conc
  origin := P.origin.symm
  u_one := by rw [P.v_one]; ring
  v_one := by rw [P.u_one]; ring
  bend := by
    intro s hs t ht
    apply (secant_bound_iff hκ hs.1 ht.1).mpr
    have h := (secant_bound_iff hκ ht.1 hs.1).mp (P.bend t ht s hs)
    rw [← P.origin]
    exact bend_pair_symm h

theorem swap_mass {κ q m d : ℝ} (hκ : 0 < κ) (P : TwoArmProfile κ q m d) :
    densityMass (swapProfile hκ P).u (swapProfile hκ P).v (swapProfile hκ P).remainder =
      densityMass P.u P.v P.remainder := by
  change (∫ t in (0 : ℝ)..1, Real.exp (P.v t) + Real.exp (P.u t)) + P.remainder = _
  unfold densityMass
  apply congrArg (· + P.remainder)
  apply intervalIntegral.integral_congr
  intro t ht
  exact add_comm _ _

theorem feasible_swap {κ q m d : ℝ} (hκ : 0 < κ) :
    FeasibleHeight κ q m d ↔ FeasibleHeight κ (-q) m (-d) := by
  constructor
  · rintro ⟨P, hP⟩
    exact ⟨swapProfile hκ P, (swap_mass hκ P).trans hP⟩
  · rintro ⟨P, hP⟩
    have h := (swap_mass hκ P).trans hP
    let P' := swapProfile hκ P
    have hf : FeasibleHeight κ (-(-q)) m (-(-d)) := ⟨P', h⟩
    simpa using hf

theorem feasible_envelope {κ δ q d : ℝ} (hκ : 1 ≤ κ)
    (hrel : (κ + 1) * δ = κ - 1) :
    FeasibleHeight κ q (-Real.log (signedMass δ q d)) d := by
  by_cases hd : 0 ≤ d
  · simp only [signedMass, if_pos hd]
    exact ⟨envelopeProfile hκ hrel, envelope_normalized δ q d⟩
  · apply (feasible_swap (by linarith : 0 < κ)).mpr
    simp only [signedMass, if_neg hd]
    exact ⟨envelopeProfile hκ hrel, envelope_normalized δ (-q) (-d)⟩

theorem feasible_bound {κ δ q m d : ℝ} (hκ : 1 ≤ κ)
    (hrel : (κ + 1) * δ = κ - 1) (h : FeasibleHeight κ q m d) :
    m ≤ -Real.log (signedMass δ q d) := by
  by_cases hd : 0 ≤ d
  · obtain ⟨P, hP⟩ := h
    simpa only [signedMass, if_pos hd] using profile_likelihood_bound hκ hrel hd P hP
  · obtain ⟨P, hP⟩ := (feasible_swap (by linarith : 0 < κ)).mp h
    have hd' : 0 ≤ -d := by linarith
    simpa only [signedMass, if_neg hd] using profile_likelihood_bound hκ hrel hd' P hP

theorem signed_mass_pos (δ q d : ℝ) : 0 < signedMass δ q d := by
  unfold signedMass
  split_ifs <;> exact mass_pos _ _ _

theorem likelihood_optimal_iff {κ δ q m d : ℝ} (hκ : 1 ≤ κ)
    (hrel : (κ + 1) * δ = κ - 1) :
    LikelihoodOptimal κ q m d ↔
      IsMinOn (signedMass δ q) univ d ∧ m = -Real.log (signedMass δ q d) := by
  constructor
  · rintro ⟨hf, hopt⟩
    have hupper := feasible_bound hκ hrel hf
    have hlower := hopt _ d (feasible_envelope hκ hrel)
    have hm : m = -Real.log (signedMass δ q d) := le_antisymm hupper hlower
    refine ⟨?_, hm⟩
    intro e he
    have h := hopt _ e (feasible_envelope hκ hrel)
    rw [hm] at h
    exact (Real.log_le_log_iff (signed_mass_pos δ q d) (signed_mass_pos δ q e)).mp (by linarith)
  · rintro ⟨hmin, hm⟩
    refine ⟨?_, ?_⟩
    · rw [hm]
      exact feasible_envelope hκ hrel
    · intro m' d' hf
      have hb := feasible_bound hκ hrel hf
      have hlog := Real.log_le_log (signed_mass_pos δ q d) (hmin (mem_univ d'))
      rw [hm]
      linarith

theorem weighted_loglikelihood (q m d : ℝ) :
    ((1 + q) / 2) * (m + (1 - q) * d) +
      ((1 - q) / 2) * (m - (1 + q) * d) = m := by ring

/- Canonical module: Minima.lean -/
theorem signed_mass_equal_abs (δ d : ℝ) :
    signedMass δ 0 d = branchMass δ 0 |d| := by
  by_cases hd : 0 ≤ d
  · simp [signedMass, hd, abs_of_nonneg hd]
  · simp [signedMass, hd, abs_of_neg (lt_of_not_ge hd)]

theorem signed_mass_swap (δ q d : ℝ) : signedMass δ (-q) (-d) = signedMass δ q d := by
  rcases lt_trichotomy d 0 with hd | hd | hd
  · have hd' : 0 ≤ -d := by linarith
    simp [signedMass, hd', not_le.mpr hd]
  · subst d
    simp [signedMass, mass_zero]
  · have hd' : ¬ 0 ≤ -d := by linarith
    simp [signedMass, hd', hd.le]

theorem equal_weight_minimizers {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ d, 0 < d ∧ ∀ x,
      IsMinOn (signedMass δ 0) univ x ↔ x = d ∨ x = -d := by
  obtain ⟨d, hd, hmin, hval⟩ := branch_positive_min hδ.le hδ'
    (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1) (by linarith)
  have hstrict : StrictConvexOn ℝ (Ici 0) (branchMass δ 0) :=
    (mass_strictConvex (δ := δ) (by norm_num : (0 : ℝ) < 1)).subset
      (subset_univ _) (convex_Ici 0)
  have hglobal : IsMinOn (signedMass δ 0) univ d := by
    intro x hx
    change signedMass δ 0 d ≤ signedMass δ 0 x
    rw [signed_mass_equal_abs, signed_mass_equal_abs, abs_of_pos hd]
    exact hmin (abs_nonneg x)
  refine ⟨d, hd, ?_⟩
  intro x
  constructor
  · intro hx
    have hx' : IsMinOn (branchMass δ 0) (Ici 0) |x| := by
      intro y hy
      change 0 ≤ y at hy
      have h := hx (mem_univ y)
      change signedMass δ 0 x ≤ signedMass δ 0 y at h
      change branchMass δ 0 |x| ≤ branchMass δ 0 y
      rwa [signed_mass_equal_abs, signed_mass_equal_abs, abs_of_nonneg hy] at h
    have habs : |x| = d := hstrict.eq_of_isMinOn hx' hmin (abs_nonneg x) hd.le
    by_cases hxn : 0 ≤ x
    · exact Or.inl (by simpa [abs_of_nonneg hxn] using habs)
    · right
      rw [abs_of_neg (lt_of_not_ge hxn)] at habs
      linarith
  · rintro (rfl | rfl)
    · exact hglobal
    · intro x hx
      have hh := hglobal hx
      simpa only [signed_mass_equal_abs, abs_neg] using hh

theorem heavier_endpoint_unique {δ q : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (hq : 0 < q) (hq' : q < 1) :
    ∃ d, 0 < d ∧ ∀ x, IsMinOn (signedMass δ q) univ x ↔ x = d := by
  obtain ⟨d, hd, hmin, hval⟩ := branch_positive_min hδ hδ'
    (by linarith : -1 < q) hq' (by linarith)
  have hstrict : StrictConvexOn ℝ (Ici 0) (branchMass δ q) :=
    (mass_strictConvex (δ := δ) hq').subset (subset_univ _) (convex_Ici 0)
  have hnegative : ∀ x < 0, branchMass δ q d < signedMass δ q x := by
    intro x hx
    have hx' : 0 < -x := by linarith
    have h := (hmin hx'.le).trans_lt (orientation_strict hq hx')
    simpa only [signedMass, if_neg (not_le.mpr hx)] using h
  have hglobal : IsMinOn (signedMass δ q) univ d := by
    intro x hx
    change signedMass δ q d ≤ signedMass δ q x
    simp only [signedMass, if_pos hd.le]
    split_ifs with hxn
    · exact hmin hxn
    · have h := hnegative x (lt_of_not_ge hxn)
      simpa only [signedMass, if_neg hxn] using h.le
  refine ⟨d, hd, ?_⟩
  intro x
  constructor
  · intro hx
    have hxn : 0 ≤ x := by
      by_contra h
      have hbad := hx (mem_univ d)
      have hstrict' := hnegative x (lt_of_not_ge h)
      change signedMass δ q x ≤ signedMass δ q d at hbad
      rw [show signedMass δ q d = branchMass δ q d from if_pos hd.le] at hbad
      exact hstrict'.not_ge hbad
    have hx' : IsMinOn (branchMass δ q) (Ici 0) x := by
      intro y hy
      change 0 ≤ y at hy
      have h := hx (mem_univ y)
      change signedMass δ q x ≤ signedMass δ q y at h
      change branchMass δ q x ≤ branchMass δ q y
      simpa only [signedMass, if_pos hxn, if_pos hy] using h
    exact hstrict.eq_of_isMinOn hx' hmin hxn hd.le
  · rintro rfl
    exact hglobal

theorem ordinary_equal_weights_unique :
    ∀ x, IsMinOn (signedMass 0 0) univ x ↔ x = 0 := by
  have hmin : IsMinOn (branchMass 0 0) (Ici 0) 0 :=
    (branch_zero_min_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  have hstrict : StrictConvexOn ℝ (Ici 0) (branchMass 0 0) :=
    (mass_strictConvex (δ := 0) (by norm_num : (0 : ℝ) < 1)).subset
      (subset_univ _) (convex_Ici 0)
  intro x
  constructor
  · intro hx
    have hx' : IsMinOn (branchMass 0 0) (Ici 0) |x| := by
      intro y hy
      change 0 ≤ y at hy
      have h := hx (mem_univ y)
      change signedMass 0 0 x ≤ signedMass 0 0 y at h
      change branchMass 0 0 |x| ≤ branchMass 0 0 y
      simpa only [signed_mass_equal_abs, abs_of_nonneg hy] using h
    have h := hstrict.eq_of_isMinOn hx' hmin (abs_nonneg x) (by simp)
    exact abs_eq_zero.mp h
  · rintro rfl y hy
    change signedMass 0 0 0 ≤ signedMass 0 0 y
    rw [signed_mass_equal_abs, signed_mass_equal_abs, abs_zero]
    exact hmin (abs_nonneg y)

theorem equal_weight_complete {κ δ : ℝ} (hκ : 1 ≤ κ)
    (hrel : (κ + 1) * δ = κ - 1) (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ d m, 0 < d ∧ ∀ d' m', LikelihoodOptimal κ 0 m' d' ↔
      m' = m ∧ (d' = d ∨ d' = -d) := by
  obtain ⟨d, hd, hclass⟩ := equal_weight_minimizers hδ hδ'
  refine ⟨d, -Real.log (branchMass δ 0 d), hd, ?_⟩
  intro d' m'
  rw [likelihood_optimal_iff hκ hrel, hclass]
  constructor
  · rintro ⟨hbranch, hm⟩
    refine ⟨?_, hbranch⟩
    rw [hm, signed_mass_equal_abs]
    rcases hbranch with rfl | rfl <;> simp [abs_of_pos hd]
  · rintro ⟨hm, hbranch⟩
    refine ⟨hbranch, ?_⟩
    rw [hm, signed_mass_equal_abs]
    rcases hbranch with rfl | rfl <;> simp [abs_of_pos hd]

theorem source_nonunique : ∃ m d : ℝ, 0 < d ∧
    LikelihoodOptimal 2 0 m d ∧ LikelihoodOptimal 2 0 m (-d) ∧ d ≠ -d := by
  obtain ⟨d, m, hd, h⟩ := equal_weight_complete (κ := 2) (δ := 1 / 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨m, d, hd, (h d m).mpr ⟨rfl, Or.inl rfl⟩,
    (h (-d) m).mpr ⟨rfl, Or.inr rfl⟩, ?_⟩
  linarith

theorem positive_arm_densities_differ {δ q m d t : ℝ} (hd : 0 < d) (ht : 0 < t) :
    Real.exp (envelopeMinus δ q m d t) < Real.exp (envelopePlus δ q m d t) := by
  apply Real.exp_lt_exp.mpr
  unfold envelopeMinus envelopePlus slopeMinus slopePlus
  nlinarith [mul_pos hd ht]

/- Canonical module: StarModel.lean -/
theorem star_exact_union {ι : Type*} [Nonempty ι] [DecidableEq ι]
    {κ : ℝ} {R : ι → ℝ} {u : ι → ℝ → ℝ} (hκ : 1 ≤ κ) :
    StarBent κ R u ↔ ∃ r, StarScaled κ r R u := by
  simp only [StarBent, StarScaled, bent_iff_union_scaled hκ]
  constructor
  · rintro ⟨hs, r, hr⟩
    exact ⟨r, hs, hr⟩
  · rintro ⟨r, hs, hr⟩
    exact ⟨hs, r, hr⟩

theorem star_scaled_convex {ι : Type*} [DecidableEq ι]
    {κ : ℝ} {r : ι} {R : ι → ℝ} :
    Convex ℝ {u : ι → ℝ → ℝ | StarScaled κ r R u} := by
  intro u hu v hv a b ha hb hab
  change StarScaled κ r R (fun i t => a * u i t + b * v i t)
  rcases hu with ⟨⟨huconc, huorigin⟩, huineq⟩
  rcases hv with ⟨⟨hvconc, hvorigin⟩, hvineq⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i
    refine ⟨convex_Icc _ _, ?_⟩
    intro x hx y hy c d hc hd hcd
    have h₁ := huconc i |>.2 hx hy hc hd hcd
    have h₂ := hvconc i |>.2 hx hy hc hd hcd
    simp only [smul_eq_mul] at h₁ h₂ ⊢
    have hm₁ := mul_le_mul_of_nonneg_left h₁ ha
    have hm₂ := mul_le_mul_of_nonneg_left h₂ hb
    nlinarith
  · intro i j
    simp only [huorigin i j, hvorigin i j]
  · intro i j hij x hx y hy
    obtain ⟨s, hs, rfl⟩ := hx
    obtain ⟨t, ht, rfl⟩ := hy
    have h₁ := huineq i j hij ((u i s - u i 0) / s) ⟨s, hs, rfl⟩
      ((u j t - u j 0) / t) ⟨t, ht, rfl⟩
    have h₂ := hvineq i j hij ((v i s - v i 0) / s) ⟨s, hs, rfl⟩
      ((v j t - v j 0) / t) ⟨t, ht, rfl⟩
    have hm₁ := mul_le_mul_of_nonneg_left h₁ ha
    have hm₂ := mul_le_mul_of_nonneg_left h₂ hb
    split_ifs at * <;> dsimp at * <;>
      simp only [sub_div, add_div, mul_div_assoc] at * <;> nlinarith

theorem optimal_over_star_union {ι : Type*} [Nonempty ι] [DecidableEq ι]
    {κ : ℝ} {R : ι → ℝ} (hκ : 1 ≤ κ)
    (score : (ι → ℝ → ℝ) → ℝ) (fits : ι → (ι → ℝ → ℝ))
    (hfits : ∀ r, StarScaled κ r R (fits r))
    (hopt : ∀ r u, StarScaled κ r R u → score u ≤ score (fits r))
    (rbest : ι) (hbest : ∀ r, score (fits r) ≤ score (fits rbest)) :
    StarBent κ R (fits rbest) ∧
      ∀ u, StarBent κ R u → score u ≤ score (fits rbest) := by
  refine ⟨(star_exact_union hκ).mpr ⟨rbest, hfits rbest⟩, ?_⟩
  intro u hu
  obtain ⟨r, hr⟩ := (star_exact_union hκ).mp hu
  exact (hopt r u hr).trans (hbest r)

/- This is the numerical gluing step behind the ordinary star-concavity
interpretation. R,S are distances to the spine in the stretched metric.
On the first piece, θ = lam(R+S)/R and a concave ray profile bounds its value
below by (1−θ)x+θc. The endpoint-to-spine inequality yields the full Jensen
inequality. The second piece follows by swapping endpoints. -/
theorem glue_first_piece {R S lam x y c z : ℝ} (hR : 0 < R) (hS : 0 < S)
    (hlam : 0 ≤ lam) (hc : (S * x + R * y) / (R + S) ≤ c)
    (hz : (1 - lam * (R + S) / R) * x + (lam * (R + S) / R) * c ≤ z) :
    (1 - lam) * x + lam * y ≤ z := by
  have hRS : 0 < R + S := by linarith
  have hc' := (div_le_iff₀ hRS).mp hc
  have hmult := mul_le_mul_of_nonneg_left hc' hlam
  apply (mul_le_mul_iff_right₀ hR).mp
  have hz' := (mul_le_mul_iff_right₀ hR).mpr hz
  have heq : R * ((1 - lam * (R + S) / R) * x + (lam * (R + S) / R) * c) =
      R * x - lam * (R + S) * x + lam * (R + S) * c := by
    field_simp [ne_of_gt hR] <;> ring
  rw [heq] at hz'
  nlinarith


/- Literal realization of the secant counterexample by affine profiles on
unit arms; no feasibility predicate is replaced by an arbitrary set. -/
theorem affine_star_iff {ι : Type*} (κ c : ℝ) (a : ι → ℝ) :
    StarBent κ (fun _ : ι => 1) (fun i t => c + a i * t) ↔
      ∀ i j, i ≠ j → BendPair κ (a i) (a j) := by
  constructor
  · intro h i j hij
    exact h.2 i j hij (a i) ⟨1, ⟨by norm_num, le_rfl⟩, by simp⟩
      (a j) ⟨1, ⟨by norm_num, le_rfl⟩, by simp⟩
  · intro h
    refine ⟨⟨fun i => affine_concave c (a i), ?_⟩, ?_⟩
    · intro i j
      simp
    · intro i j hij x hx y hy
      obtain ⟨s, hs, hxs⟩ := hx
      obtain ⟨t, ht, hyt⟩ := hy
      have hx' : x = a i := by simpa [ne_of_gt hs.1] using hxs
      have hy' : y = a j := by simpa [ne_of_gt ht.1] using hyt
      simpa [hx', hy'] using h i j hij

theorem affine_star_nonconvex {κ : ℝ} (hκ : 1 < κ) :
    StarBent κ (fun _ : Fin 2 => 1)
      (fun i t => (if i = 0 then κ else -1) * t) ∧
    StarBent κ (fun _ : Fin 2 => 1)
      (fun i t => (if i = 0 then -1 else κ) * t) ∧
    ¬ StarBent κ (fun _ : Fin 2 => 1)
      (fun _ t => ((κ - 1) / 2) * t) := by
  have hpair := pair_midpoint_counterexample hκ
  have hiff : ∀ a : Fin 2 → ℝ,
      StarBent κ (fun _ : Fin 2 => 1) (fun i t => a i * t) ↔
        ∀ i j, i ≠ j → BendPair κ (a i) (a j) := by
    intro a
    simpa using affine_star_iff κ 0 a
  refine ⟨(hiff _).mpr ?_, (hiff _).mpr ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro h
    exact hpair.2.2 ((hiff _).mp h 0 1 (by decide))

/- Canonical module: SourceDensity.lean -/
theorem source_logs_bent {κ q m d : ℝ} (hκ : 0 < κ) (P : TwoArmProfile κ q m d) :
    StarBent κ sourceRadii (sourceLogs P) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i
    · simpa [sourceRadii, sourceLogs] using! P.u_conc
    · simpa [sourceRadii, sourceLogs] using! P.v_conc
    · simpa [sourceRadii, sourceLogs] using!
        (concaveOn_const (s := Icc (0 : ℝ) 0) (P.u 0) (convex_Icc 0 0))
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [sourceLogs, P.origin]
  · intro i j hij a ha b hb
    obtain ⟨s, hs, rfl⟩ := ha
    obtain ⟨t, ht, rfl⟩ := hb
    fin_cases i <;> fin_cases j <;> simp only [sourceRadii] at hs ht <;> norm_num at *
    · have h := (secant_bound_iff hκ hs.1 ht.1).mp (P.bend s hs t ht)
      simpa [sourceLogs, ← P.origin] using h
    · have h := (secant_bound_iff hκ ht.1 hs.1).mp (P.bend t ht s hs)
      simpa [sourceLogs, ← P.origin] using bend_pair_symm h

theorem source_density_common_origin {κ q m d : ℝ} (P : TwoArmProfile κ q m d) :
    ∀ i j, supportedDensity sourceRadii (sourceLogs P) i 0 =
      supportedDensity sourceRadii (sourceLogs P) j 0 := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [supportedDensity, sourceRadii, sourceLogs, P.origin]

theorem source_density_zero_unused {κ q m d t : ℝ} (P : TwoArmProfile κ q m d)
    (ht : 0 < t) : supportedDensity sourceRadii (sourceLogs P) 2 t = 0 := by
  simp [supportedDensity, sourceRadii, not_le.mpr ht, ht.ne']

theorem source_density_zero_tail {κ q m d t : ℝ} (P : TwoArmProfile κ q m d)
    (ht : 1 < t) (i : Fin 3) : supportedDensity sourceRadii (sourceLogs P) i t = 0 := by
  fin_cases i <;> simp [supportedDensity, sourceRadii, not_le.mpr ht, show ¬ t ≤ 0 by linarith, show t ≠ 0 by linarith]

theorem source_density_interval_mass {κ q m d : ℝ} (P : TwoArmProfile κ q m d)
    (hrem : P.remainder = 0) :
    (∫ t in (0 : ℝ)..1, supportedDensity sourceRadii (sourceLogs P) 0 t +
      supportedDensity sourceRadii (sourceLogs P) 1 t) = densityMass P.u P.v P.remainder := by
  rw [densityMass, hrem, add_zero]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa using ht
  simp [supportedDensity, sourceRadii, sourceLogs, ht']

theorem source_density_normalized {κ δ q m d : ℝ} (hκ : 1 ≤ κ)
    (hrel : (κ + 1) * δ = κ - 1)
    (hm : m = -Real.log (branchMass δ q d)) :
    let P : TwoArmProfile κ q m d := envelopeProfile hκ hrel
    StarBent κ sourceRadii (sourceLogs P) ∧
      (∫ t in (0 : ℝ)..1, supportedDensity sourceRadii (sourceLogs P) 0 t +
        supportedDensity sourceRadii (sourceLogs P) 1 t) = 1 := by
  dsimp only
  refine ⟨source_logs_bent (by linarith) _, ?_⟩
  rw [source_density_interval_mass _ rfl]
  subst m
  exact envelope_normalized δ q d

end BentLikelihoodChallenge
