import BentLikelihood.Orientation
import BentLikelihood.Normalizer

noncomputable section
open Set MeasureTheory
namespace BentLikelihood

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

end BentLikelihood
