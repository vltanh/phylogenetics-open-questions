module

public import ClockJC.Core

@[expose] public section

namespace ClockJC

noncomputable section

open Set Filter
open scoped BigOperators Topology

private theorem inward_factor_derivatives (s : ℝ) :
    HasDerivAt (fun e : ℝ => scaledProbability (s+e) (s-2*e) 0) 0 0 ∧
    HasDerivAt (fun e : ℝ => scaledProbability (s+e) (s-2*e) 1) (8*s) 0 ∧
    HasDerivAt (fun e : ℝ => scaledProbability (s+e) (s-2*e) 2) (-4*s) 0 ∧
    HasDerivAt (fun e : ℝ => scaledProbability (s+e) (s-2*e) 3) 0 0 := by
  have ha : HasDerivAt (fun e : ℝ => s + e) 1 0 := by
    convert (hasDerivAt_const (0 : ℝ) s).add (hasDerivAt_id (0 : ℝ)) using 1 <;> (first | rfl | ring)
  have hb : HasDerivAt (fun e : ℝ => s-2*e) (-2) 0 := by
    convert (hasDerivAt_const (0 : ℝ) s).sub ((hasDerivAt_id (0 : ℝ)).const_mul 2) using 1 <;>
      (first | rfl | ring)
  have hx : HasDerivAt (fun e : ℝ => (s+e)^2) (2*s) 0 := by
    convert ha.pow 2 using 1; ring
  have hy : HasDerivAt (fun e : ℝ => (s+e)*(s-2*e)) (-s) 0 := by
    convert ha.mul hb using 1; ring
  have hz : HasDerivAt (fun e : ℝ => (s+e)^2*(s-2*e)) 0 0 := by
    convert hx.mul hb using 1; ring
  have ho := hasDerivAt_const (0 : ℝ) (1 : ℝ)
  constructor
  · convert ((ho.add (hx.const_mul 3)).add (hy.const_mul 6)).add (hz.const_mul 6) using 1
    · funext e; simp [scaledProbability]; ring
    · ring
  constructor
  · convert ((ho.add (hx.const_mul 3)).sub (hy.const_mul 2)).sub (hz.const_mul 2) using 1
    · funext e; simp [scaledProbability]; ring
    · ring
  constructor
  · convert ((ho.sub hx).add (hy.const_mul 2)).sub (hz.const_mul 2) using 1
    · funext e; simp [scaledProbability]; ring
    · ring
  · convert ((ho.sub hx).sub (hy.const_mul 2)).add (hz.const_mul 2) using 1
    · funext e; simp [scaledProbability]; ring
    · ring

private theorem inward_log_derivative (n : Weights) (s : ℝ)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun e : ℝ => logLikelihood n (s+e) (s-2*e))
      (4*s*(3 * (n 1 : ℝ) - (n 1 : ℝ) - (n 2 : ℝ)) / scaledProbability s s 1) 0 := by
  have hn := probability_positive s s hs ⟨hs.1.le, le_rfl⟩
  have hd := inward_factor_derivatives s
  have hA := (hd.1.log (by simpa using (hn 0).ne')).const_mul (n 0 : ℝ)
  have hB := (hd.2.1.log (by simpa using (hn 1).ne')).const_mul (n 1 : ℝ)
  have hC := (hd.2.2.1.log (by simpa using (hn 2).ne')).const_mul (n 2 : ℝ)
  have hD := (hd.2.2.2.log (by simpa using (hn 3).ne')).const_mul (n 3 : ℝ)
  have heq : scaledProbability s s 2 = scaledProbability s s 1 := by
    simp [scaledProbability]
    ring
  convert ((hA.add hB).add hC).add hD using 1
  · funext e
    simp only [logLikelihood, Fin.sum_univ_four, Pi.add_apply]
  · simp only [mul_zero, sub_zero, add_zero, zero_div, zero_add, heq]
    ring

theorem inward_star_derivative (n : Weights) (s : ℝ)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (fun e : ℝ => logLikelihood n (s+e) (s-2*e)) 0 =
      4*s*(3 * (n 1 : ℝ) - (n 1 : ℝ) - (n 2 : ℝ)) / scaledProbability s s 1 := by
  exact (inward_log_derivative n s hs).deriv

private theorem log_of_likelihood (n : Weights) (x y : ℝ)
    (hp : ∀ i, 0 < scaledProbability x y i) :
    Real.log (likelihood n x y) = logLikelihood n x y := by
  unfold likelihood logLikelihood
  rw [Real.log_prod (fun i _ => (pow_pos (hp i) _).ne')]
  simp only [Real.log_pow]

private theorem local_increase {f : ℝ → ℝ} {d ε : ℝ}
    (hf : HasDerivAt f d 0) (hd : 0 < d) (hε : 0 < ε) :
    ∃ h, 0 < h ∧ h < ε ∧ f 0 < f h := by
  have hslope : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h⁻¹ * (f h - f 0) := by
    simpa only [zero_add, smul_eq_mul] using
      hf.tendsto_slope_zero_right.eventually (eventually_gt_nhds hd)
  have hsmall : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < ε :=
    (eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds
  have hpositive : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  obtain ⟨h, hh, hlt, hgood⟩ := (hpositive.and (hsmall.and hslope)).exists
  exact ⟨h, hh, hlt, sub_pos.mp (pos_of_mul_pos_right hgood (inv_nonneg.mpr hh.le))⟩

theorem interior_star_improvement (n : Weights) (s : ℝ)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hc : n 1 + n 2 < 3 * n 1) :
    ∃ x y, interior x y ∧ likelihood n s s < likelihood n x y := by
  have h0 := probability_positive s s hs ⟨hs.1.le, le_rfl⟩
  have hsign : 0 < 3 * (n 1 : ℝ) - (n 1 : ℝ) - (n 2 : ℝ) := by
    have hc' : (n 1 : ℝ) + n 2 < 3 * (n 1 : ℝ) := by exact_mod_cast hc
    linarith
  have hderiv : 0 < 4*s*(3 * (n 1 : ℝ) - (n 1 : ℝ) - (n 2 : ℝ)) /
      scaledProbability s s 1 :=
    div_pos (mul_pos (mul_pos (by norm_num) hs.1) hsign) (h0 1)
  let ε := min (s / 3) ((1 - s) / 2)
  have hε : 0 < ε := lt_min (by linarith [hs.1]) (by linarith [hs.2])
  obtain ⟨e, he, heε, hbetter⟩ := local_increase (inward_log_derivative n s hs) hderiv hε
  have hleft : e < s / 3 := heε.trans_le (min_le_left _ _)
  have hright : e < (1 - s) / 2 := heε.trans_le (min_le_right _ _)
  have hi : interior (s+e) (s-2*e) := ⟨by linarith [hs.1], by linarith, by linarith [hs.2]⟩
  have h1 := probability_positive (s+e) (s-2*e) ⟨hi.1.trans hi.2.1, hi.2.2⟩
    ⟨hi.1.le, hi.2.1.le⟩
  have hL : 0 < likelihood n (s+e) (s-2*e) :=
    Finset.prod_pos (fun i _ => pow_pos (h1 i) _)
  refine ⟨s+e, s-2*e, hi, ?_⟩
  apply (Real.log_lt_log_iff _ hL).mp
  · rw [log_of_likelihood n s s h0, log_of_likelihood n _ _ h1]
    simpa using hbetter
  · exact Finset.prod_pos (fun i _ => pow_pos (h0 i) _)

theorem saturated_star_sufficient (n : Weights)
    (ha : 16 * n 0 ≤ total n)
    (hb : 4 * (n 0 + n 1) ≤ total n)
    (ho : 4 * (2 * n 0 + n 2) ≤ 2 * total n) :
    GlobalOptimum n 0 0 := by
  refine ⟨⟨le_rfl, le_rfl, by norm_num⟩, ?_⟩
  intro x y h
  have hpos := probability_nonnegative x y h
  obtain ⟨hy, hyx, hx1⟩ := h
  have hx0 := hy.trans hyx
  let a := 4 * ((n 0 : ℝ) + n 1) - total n
  let b := 4 * (2 * (n 0 : ℝ) + n 2) - 2 * total n
  let c := 6 * (n 0 : ℝ) - 2 * n 1 - 2 * n 2 + 2 * n 3
  have htotal : (total n : ℝ) = (n 0 : ℝ) + n 1 + n 2 + n 3 := by
    simp [total, Fin.sum_univ_four]
  have hca : a ≤ 0 := sub_nonpos.mpr (by exact_mod_cast hb)
  have hcb : b ≤ 0 := sub_nonpos.mpr (by exact_mod_cast ho)
  have hcabc : a + b + c ≤ 0 := by
    dsimp [a, b, c]
    have hreal : 16 * (n 0 : ℝ) ≤ total n := by exact_mod_cast ha
    linarith
  have hm₁ : 0 ≤ x^2 - x*y := by
    nlinarith only [mul_nonneg hx0 (sub_nonneg.mpr hyx)]
  have hm₂ : 0 ≤ x*y - x^2*y := by
    nlinarith only [mul_nonneg (mul_nonneg hx0 hy) (sub_nonneg.mpr hx1)]
  have hm₃ : 0 ≤ x^2*y := mul_nonneg (sq_nonneg x) hy
  have hsum : (∑ i : Fin 4, (n i : ℝ) * (scaledProbability x y i - 1)) ≤ 0 := by
    have heq : (∑ i : Fin 4, (n i : ℝ) * (scaledProbability x y i - 1)) =
        a * (x ^ 2 - x*y) + (a+b)*(x*y-x^2*y) + (a+b+c)*x^2*y := by
      simp [Fin.sum_univ_four, scaledProbability, a, b, c, htotal]
      ring
    rw [heq]
    have h₁ := mul_nonpos_of_nonpos_of_nonneg hca hm₁
    have h₂ := mul_nonpos_of_nonpos_of_nonneg (add_nonpos hca hcb) hm₂
    have h₃ := mul_nonpos_of_nonpos_of_nonneg hcabc hm₃
    linarith only [h₁, h₂, h₃]
  have hpow (i : Fin 4) : scaledProbability x y i ^ n i ≤
      Real.exp ((n i : ℝ) * (scaledProbability x y i - 1)) := by
    rw [Real.exp_natCast_mul]
    apply pow_le_pow_left₀ (hpos i)
    linarith only [Real.add_one_le_exp (scaledProbability x y i - 1)]
  have hone : likelihood n 0 0 = 1 := by
    unfold likelihood
    apply Finset.prod_eq_one
    intro i _
    fin_cases i <;> simp [scaledProbability]
  rw [hone, likelihood]
  calc
    _ ≤ ∏ i : Fin 4, Real.exp ((n i : ℝ) * (scaledProbability x y i - 1)) :=
      Finset.prod_le_prod₀ (fun i _ => pow_nonneg (hpos i) _) (fun i _ => hpow i)
    _ = Real.exp (∑ i : Fin 4, (n i : ℝ) * (scaledProbability x y i - 1)) := by
      rw [Real.exp_sum]
    _ ≤ 1 := Real.exp_le_one_iff.mpr hsum

end

end ClockJC
