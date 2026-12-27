module
public import ExactLevelTwo.Defs
public noncomputable section

namespace ExactLevelTwo

open Set

private theorem P_derivative (x : ℝ) :
    deriv P x = 108*x^5 + 1050*x^4 + 2924*x^3 - 5664*x^2 + 720*x + 608 := by
  have h₆ := ((hasDerivAt_id x).pow 6).const_mul 18
  have h₅ := ((hasDerivAt_id x).pow 5).const_mul 210
  have h₄ := ((hasDerivAt_id x).pow 4).const_mul 731
  have h₃ := ((hasDerivAt_id x).pow 3).const_mul 1888
  have h₂ := ((hasDerivAt_id x).pow 2).const_mul 360
  have h₁ := (hasDerivAt_id x).const_mul 608
  have hh := (((((h₆.add h₅).add h₄).sub h₃).add h₂).add h₁).sub_const 208
  unfold P
  convert hh.deriv using 1 <;> norm_num
  ring

private theorem Q_derivative (x : ℝ) :
    deriv Q x = 354294*x^5 - 25478550*x^4 + 442097028*x^3 +
      623149848*x^2 - 425861280*x - 6938112 := by
  have h₆ := ((hasDerivAt_id x).pow 6).const_mul 59049
  have h₅ := ((hasDerivAt_id x).pow 5).const_mul 5095710
  have h₄ := ((hasDerivAt_id x).pow 4).const_mul 110524257
  have h₃ := ((hasDerivAt_id x).pow 3).const_mul 207716616
  have h₂ := ((hasDerivAt_id x).pow 2).const_mul 212930640
  have h₁ := (hasDerivAt_id x).const_mul 6938112
  have hh := (((((h₆.sub h₅).add h₄).add h₃).sub h₂).sub h₁).add_const 21413824
  unfold Q
  convert hh.deriv using 1 <;> norm_num
  ring

private theorem P_strictAnti : StrictAntiOn P (Icc (1/2 : ℝ) (2/3)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc ..) (by unfold P; fun_prop)
  intro x hx
  rw [interior_Icc] at hx
  let y := x - 1/2
  have hy : 0 ≤ y := by dsimp [y]; linarith [hx.1]
  have hy' : y ≤ 1/6 := by dsimp [y]; linarith [hx.2]
  have hbound (k : ℕ) : y^(k+1) ≤ (1/6 : ℝ)^k*y := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy hy' k) hy
  have h₁ := hbound 2
  have h₂ := hbound 3
  have h₃ := hbound 4
  have h₄ : 0 ≤ y^2 := sq_nonneg _
  have heq : deriv P x =
    -27/2 -(8769/4)*y + 432*y^2 + 5294*y^3 + 1320*y^4 + 108*y^5 := by
    rw [P_derivative]
    dsimp [y]
    ring
  rw [heq]
  nlinarith [mul_le_mul_of_nonneg_right hy' hy]

private theorem Q_strictMono : StrictMonoOn Q (Icc (61042643/10^8 : ℝ) (61042645/10^8)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc ..) (by unfold Q; fun_prop)
  intro x hx
  rw [interior_Icc] at hx
  let y := x - 3/5
  have hy : 0 ≤ y := by dsimp [y]; linarith [hx.1]
  have hy' : y ≤ 1/50 := by dsimp [y]; linarith [hx.2]
  have ht := pow_le_pow_left₀ hy hy' 4
  have heq : deriv Q x = 169054853592/3125 + (97199930394/125)*y +
      (34116402636/25)*y^2 + (1911119832/5)*y^3 - (24415668:ℝ)*y^4 + 354294*y^5 := by
    rw [Q_derivative]
    dsimp [y]
    ring
  rw [heq]
  nlinarith [pow_nonneg hy 2, pow_nonneg hy 3, pow_nonneg hy 5]

private theorem existsUnique_root_of_strictMono (f : ℝ → ℝ) {lo hi : ℝ}
    (bounds : lo < hi) (cont : ContinuousOn f (Icc lo hi))
    (mono : StrictMonoOn f (Icc lo hi)) (lower : f lo < 0) (upper : 0 < f hi) :
    ∃! z : ℝ, lo < z ∧ z < hi ∧ f z = 0 := by
  obtain ⟨z, hz, hf⟩ := intermediate_value_Icc bounds.le cont
    (show 0 ∈ Icc (f lo) (f hi) from ⟨lower.le, upper.le⟩)
  refine ⟨z, ⟨?_, ?_, hf⟩, ?_⟩
  · apply lt_of_le_of_ne hz.1
    intro h
    rw [← h] at hf
    exact lower.ne hf
  · apply lt_of_le_of_ne hz.2
    intro h
    rw [h] at hf
    exact upper.ne hf.symm
  · intro w hw
    exact mono.injOn ⟨hw.1.le, hw.2.1.le⟩ hz (hw.2.2.trans hf.symm)

/-- The stationarity polynomial has one root between one half and two thirds. -/
theorem critical_parameter : ∃! p : ℝ, 1/2 < p ∧ p < 2/3 ∧ P p = 0 := by
  have h := existsUnique_root_of_strictMono (fun x => -P x)
    (show (1/2 : ℝ) < 2/3 by norm_num)
    (by unfold P; fun_prop)
    (fun _ hy _ hz h => neg_lt_neg (P_strictAnti hy hz h))
    (by norm_num [P]) (by norm_num [P])
  simpa only [neg_eq_zero] using h

/-- The sextic has one root in the stated rational interval. -/
theorem root_isolation : ∃! z : ℝ, isolated z :=
  existsUnique_root_of_strictMono Q (by norm_num) (by unfold Q; fun_prop) Q_strictMono
    (by norm_num [Q]) (by norm_num [Q])

/-- The stated decimal approximation lies in an interval with rational endpoints. -/
theorem sharp_root_bracket (z : ℝ) (hz : isolated z) :
    610426439486258/10^15 < z ∧ z < 610426439486260/10^15 := by
  rcases hz with ⟨hlo, hhi, hz⟩
  have ha : (610426439486258/10^15 : ℝ) ∈ Icc (61042643/10^8) (61042645/10^8) := by norm_num
  have hb : (610426439486260/10^15 : ℝ) ∈ Icc (61042643/10^8) (61042645/10^8) := by norm_num
  have hzm : z ∈ Icc (61042643/10^8) (61042645/10^8) := ⟨hlo.le, hhi.le⟩
  have hqa : Q (610426439486258/10^15) < Q z := by rw [hz]; norm_num [Q]
  have hqb : Q z < Q (610426439486260/10^15) := by rw [hz]; norm_num [Q]
  exact ⟨(Q_strictMono.lt_iff_lt ha hzm).1 hqa, (Q_strictMono.lt_iff_lt hzm hb).1 hqb⟩

/-- The stationary core has a feasible rational competitor above the upper
certificate for the noncandidate generators. -/
theorem rational_core_witness : (8312/10000 : ℝ) < core (387/1000) (67/1000) (260/1000) (286/1000) := by
  norm_num [core]

/-- The part of the normalized four-side objective that depends on the allocation
between the second and third sides is a concave quadratic. The constrained
maximizer is the quadratic's vertex or the end of the feasible interval. -/
theorem core_side_optimization (p r d : ℝ) (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (hr : r ∈ Icc 0 (1-p)) (hd : 0 ≤ d) (hd₁ : d < 1) :
    let rMax := min (1-p) ((2-p)/4)
    0 ≤ rMax ∧ rMax ≤ 1-p ∧
    core ((1-d)*p) ((1-d)*(1-p-r)) ((1-d)*r) d ≤
      core ((1-d)*p) ((1-d)*(1-p-rMax)) ((1-d)*rMax) d := by
  let rMax := min (1-p) ((2-p)/4)
  change 0 ≤ rMax ∧ rMax ≤ 1-p ∧ _
  refine ⟨le_min (by linarith) (by linarith), min_le_left _ _, ?_⟩
  have hden : 0 < 1-d^3 := sub_pos.mpr (by simpa using pow_lt_pow_left₀ hd₁ hd (by decide : 3 ≠ 0))
  have hsquare : 0 ≤ (rMax-r)*(2-p-2*(rMax+r)) := by
    rcases le_total (1-p) ((2-p)/4) with h | h
    · have hmax : rMax = 1-p := min_eq_left h
      rw [hmax]
      exact mul_nonneg (by linarith [hr.2]) (by linarith [hr.2])
    · rw [show rMax = (2-p)/4 from min_eq_right h]
      calc
        _ = 2 * (((2-p)/4 - r)^2) := by ring
        _ ≥ 0 := by positivity
  have hgain :
      core ((1-d)*p) ((1-d)*(1-p-rMax)) ((1-d)*rMax) d -
        core ((1-d)*p) ((1-d)*(1-p-r)) ((1-d)*r) d =
        3*p*(1-d)^3*((rMax-r)*(2-p-2*(rMax+r))) / (1-d^3) := by
    unfold core
    rw [← sub_div]
    congr 1
    ring
  apply sub_nonneg.mp
  rw [hgain]
  exact div_nonneg (mul_nonneg (by positivity) hsquare) hden.le

/-- Matching upper certificates and a feasible lower witness identify the
level-two guarantee through the generator-ratio reduction. -/
theorem exact_constant_of_ratio_certificate (z : ℝ) (hz : isolated z)
    (reduction : IsGreatest ratios (3*tau 2-1))
    (upper : ∀ v ∈ ratios, v ≤ 3*z-1)
    (attainment : 3*z-1 ∈ ratios) : isolated (tau 2) := by
  have hgreatest : IsGreatest ratios (3*z-1) := ⟨attainment, upper⟩
  have heq : tau 2 = z := by linarith [reduction.unique hgreatest]
  rwa [heq]

end ExactLevelTwo
