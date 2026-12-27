module

public import LongIndelLength.Defs

@[expose] public section

namespace LongIndelLengthProof

open LongIndelLength MeasureTheory Finset

/-- Theorem 2, the length-k event contribution before summing its starts. -/
theorem light_tail_jump (s jump length : ℝ) (_hS : 0 ≤ s)
    (hLength : 0 < length) (hJump : 0 ≤ jump ∧ jump ≤ length) :
    Real.exp (s * jump) - 1 ≤ (jump / length) * (Real.exp (s * length) - 1) := by
  have h₀ : 0 ≤ jump / length := div_nonneg hJump.1 hLength.le
  have h₁ : jump / length ≤ 1 := (div_le_iff₀ hLength).mpr (by simpa using hJump.2)
  have h := convexOn_exp.2 (Set.mem_univ (s * length)) (Set.mem_univ 0) h₀
    (sub_nonneg.mpr h₁) (add_sub_cancel _ _)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at h
  rw [show jump / length * (s * length) = s * jump by field_simp] at h
  linarith

/-- Theorem 2, convex one-jump estimate for the capped-block process. -/
theorem capped_jump (z jump cap : ℝ) (hZ : 0 < z ∧ z ≤ 1)
    (hCap : 0 < cap) (hJump : 0 ≤ jump ∧ jump ≤ cap) :
    z ^ (-jump / cap) - 1 ≤ (jump / cap) * (z⁻¹ - 1) := by
  have h := light_tail_jump (-Real.log z / cap) jump cap
    (div_nonneg (neg_nonneg.mpr (Real.log_nonpos hZ.1.le hZ.2)) hCap.le) hCap hJump
  rw [div_mul_cancel₀ _ hCap.ne', Real.exp_neg, Real.exp_log hZ.1] at h
  rwa [Real.rpow_def_of_pos hZ.1, show Real.log z * (-jump / cap) =
    -Real.log z / cap * jump by ring]

private theorem neg_exp_quad (x : ℝ) (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x^2 / 2 := by
  have h := Real.sum_le_exp_of_nonneg hx 3
  norm_num [sum_range_succ, Nat.factorial] at h
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have hp : 0 ≤ 1 - x + x^2 / 2 := by nlinarith [sq_nonneg (x-1)]
  nlinarith [mul_le_mul_of_nonneg_right h hp, sq_nonneg (x^2)]

private theorem exp_markov {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → ℝ) (upper threshold : ℝ) (S : Set Ω)
    (hi : Integrable (fun x => Real.exp (X x)) P)
    (he : (∫ x, Real.exp (X x) ∂P) ≤ Real.exp upper)
    (hs : ∀ x ∈ S, threshold ≤ X x) :
    P.real S ≤ Real.exp (upper - threshold) := by
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]
  have hin : S ⊆ {x | Real.exp threshold ≤ Real.exp (X x)} :=
    fun x hx => Real.exp_le_exp.mpr (hs x hx)
  apply (mul_le_mul_of_nonneg_left (measureReal_mono hin) (Real.exp_pos threshold).le).trans
  exact (mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall
    (fun _ => (Real.exp_pos _).le)) hi (Real.exp threshold)).trans he

/-- Theorem 2, the capped Chernoff argument at the MGF interface. -/
theorem capped_lower_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (survivors : Ω → ℝ) (_hMeas : Measurable survivors)
    (rootLength cap survival epsilon : ℝ)
    (hRoot : 0 < rootLength) (hCap : 0 < cap) (hSurvival : 0 < survival ∧ survival ≤ 1)
    (hEpsilon : 0 < epsilon ∧ epsilon < 1)
    (hMoment : ∀ theta ≥ 0,
      Integrable (fun x => Real.exp (-theta * survivors x / cap)) P ∧
      (∫ x, Real.exp (-theta * survivors x / cap) ∂P) ≤
        cappedMoment rootLength cap survival theta) :
    P.real {x | survivors x ≤ (1 - epsilon) * rootLength * survival} ≤
      cappedFailure rootLength cap survival epsilon := by
  obtain ⟨hi, hm⟩ := hMoment epsilon hEpsilon.1.le
  let x := 1 - survival + survival * Real.exp (-epsilon)
  have hx : 0 < x := add_pos_of_nonneg_of_pos (sub_nonneg.mpr hSurvival.2)
    (mul_pos hSurvival.1 (Real.exp_pos _))
  rw [cappedMoment, Real.rpow_def_of_pos hx] at hm
  apply (exp_markov P (fun x => -epsilon * survivors x / cap) _
    (-epsilon * ((1 - epsilon) * rootLength * survival) / cap) _ hi hm
    (fun x hx => div_le_div_of_nonneg_right
      (mul_le_mul_of_nonpos_left hx (neg_nonpos.mpr hEpsilon.1.le)) hCap.le)).trans
  have hlog : Real.log x ≤ survival * (-epsilon + epsilon^2 / 2) := by
    apply (Real.log_le_sub_one_of_pos hx).trans
    unfold x
    linarith [mul_le_mul_of_nonneg_left (neg_exp_quad epsilon hEpsilon.1.le) hSurvival.1.le]
  unfold cappedFailure
  apply Real.exp_le_exp.mpr
  apply (sub_le_sub (mul_le_mul_of_nonneg_right hlog
    (div_nonneg hRoot.le hCap.le)) le_rfl).trans
  apply le_of_eq
  ring

/-- Theorem 2, use the integrated generator bound for the unbounded light tail. -/
theorem light_tail_lower_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (survivors : Ω → ℝ) (_hMeas : Measurable survivors)
    (rootLength survival epsilon theta : ℝ)
    (_hRoot : 0 < rootLength) (_hSurvival : 0 < survival ∧ survival ≤ 1)
    (_hEpsilon : 0 < epsilon ∧ epsilon < 1) (hTheta : 0 < theta)
    (hIntegrable : Integrable (fun x => Real.exp (-theta * survivors x)) P)
    (hMoment : (∫ x, Real.exp (-theta * survivors x) ∂P) ≤
      Real.exp (-rootLength * theta * survival * (1 - epsilon / 2))) :
    P.real {x | survivors x ≤ (1 - epsilon) * rootLength * survival} ≤
      lightTailFailure rootLength survival epsilon theta := by
  apply (exp_markov P (fun x => -theta * survivors x) _
    (-theta * ((1 - epsilon) * rootLength * survival)) _ hIntegrable hMoment
    (fun x hx => mul_le_mul_of_nonpos_left hx (neg_nonpos.mpr hTheta.le))).trans
  unfold lightTailFailure
  apply Real.exp_le_exp.mpr
  exact le_of_eq (by ring)

/-- Theorem 2, Chebyshev applied to the compensated count, with the
squared-jump calculation supplied as an interface hypothesis. -/
theorem second_moment_lower_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (survivors martingale : Ω → ℝ)
    (_hMeas : Measurable survivors) (_hMartingale : Measurable martingale)
    (rootLength exposure epsilon integratedSecond : ℝ)
    (hRoot : 0 < rootLength) (hEpsilon : 0 < epsilon)
    (hDrift : ∀ x, rootLength + martingale x ≤ Real.exp exposure * survivors x)
    (hIntegrable : Integrable (fun x => martingale x ^ 2) P)
    (hSecond : (∫ x, martingale x ^ 2 ∂P) ≤
      rootLength * Real.exp (2 * exposure) * integratedSecond) :
    P.real {x | survivors x ≤ (1 - epsilon) * rootLength * Real.exp (-exposure)} ≤
      secondMomentFailure exposure integratedSecond rootLength epsilon := by
  have hin : {x | survivors x ≤ (1 - epsilon) * rootLength * Real.exp (-exposure)} ⊆
      {x | (epsilon * rootLength)^2 ≤ martingale x ^ 2} := by
    intro x hx
    have hb := mul_le_mul_of_nonneg_left (show survivors x ≤ _ from hx) (Real.exp_pos exposure).le
    rw [Real.exp_neg, mul_left_comm (Real.exp exposure) ((1 - epsilon) * rootLength),
      mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one] at hb
    have hm : epsilon * rootLength ≤ -martingale x := by linarith [hDrift x]
    simpa using pow_le_pow_left₀ (mul_pos hEpsilon hRoot).le hm 2
  apply (measureReal_mono hin).trans
  have hm := (mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (fun x => sq_nonneg (martingale x))) hIntegrable
    ((epsilon * rootLength)^2)).trans hSecond
  rw [mul_comm, ← le_div_iff₀ (by positivity : 0 < (epsilon*rootLength)^2)] at hm
  apply hm.trans_eq
  unfold secondMomentFailure
  field_simp

/-- The stopped insertion count controls the upper length at a leaf. -/
theorem insertion_tail_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (bad : Set Ω) (insertions : Ω → ℝ)
    (L κ s b : ℝ) (hs : 0 < s)
    (hbad : ∀ ω ∈ bad, κ * L ≤ insertions ω)
    (hint : Integrable (fun ω => Real.exp (s * insertions ω)) P)
    (hmgf : (∫ ω, Real.exp (s * insertions ω) ∂P) ≤
      Real.exp (((1+κ)*L + 1)*b)) :
    P.real bad ≤ Real.exp b * Real.exp (-L*(s*κ-(1+κ)*b)) := by
  apply (exp_markov P (fun ω => s * insertions ω) _ (s * (κ*L)) bad hint hmgf
    (fun ω h => mul_le_mul_of_nonneg_left (hbad ω h) hs.le)).trans_eq
  rw [← Real.exp_add]
  congr 1
  ring

/-- The stopped sum of truncated insertion sizes is bounded by its martingale
part plus an upper bound on the compensator. -/
theorem insertion_second_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (bad : Set Ω) (count martingale : Ω → ℝ)
    (L σ b₁ V : ℝ) (hgap : 0 < σ*L - ((1+σ)*L+1)*b₁)
    (hcross : ∀ ω ∈ bad, σ*L ≤ count ω)
    (hcomp : ∀ ω, count ω ≤ ((1+σ)*L+1)*b₁ + martingale ω)
    (hint : Integrable (fun ω => martingale ω ^ 2) P)
    (hsecond : (∫ ω, martingale ω ^ 2 ∂P) ≤ ((1+σ)*L+1)*V) :
    P.real bad ≤ ((1+σ)*L+1)*V / (σ*L - ((1+σ)*L+1)*b₁)^2 := by
  have hin : bad ⊆ {ω | (σ*L - ((1+σ)*L+1)*b₁)^2 ≤ martingale ω ^ 2} := by
    intro ω hω
    exact pow_le_pow_left₀ hgap.le (by linarith [hcross ω hω, hcomp ω]) 2
  apply (measureReal_mono hin).trans
  rw [le_div_iff₀ (sq_pos_of_pos hgap), mul_comm]
  exact (mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (fun ω => sq_nonneg (martingale ω))) hint _).trans hsecond

end LongIndelLengthProof
