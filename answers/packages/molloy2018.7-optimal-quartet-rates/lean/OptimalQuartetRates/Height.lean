module

public import OptimalQuartetRates.Defs

@[expose] public noncomputable section

namespace OptimalQuartetRates

open Real Set

theorem rateDenominator_pos (τ r : ℝ) (hr : 0 < r) : 0 < rateDenominator τ r := by
  unfold rateDenominator
  positivity

theorem coefficient_pos (τ r : ℝ) (hr : 0 < r) : 0 < coefficient τ r := by
  exact one_div_pos.mpr (rateDenominator_pos τ r hr)

theorem exp_le_heightTerm (τ r : ℝ) (hτ : 0 < τ) (hr : 0 < r) :
    exp (τ*r) ≤ heightTerm τ r := by
  apply (le_div_iff₀ hr).mpr
  linarith [Real.add_one_le_exp (τ*r), mul_pos hτ hr]

theorem heightTerm_pos (τ r : ℝ) (hτ : 0 < τ) (hr : 0 < r) : 0 < heightTerm τ r := by
  exact (Real.exp_pos _).trans_le (exp_le_heightTerm τ r hτ hr)

private lemma expCorrection : StrictMonoOn (fun x : ℝ => 1 + exp x * (x - 1)) (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (by fun_prop)
  rw [interior_Ici]
  intro x hx
  have xp : 0 < x := hx
  have d : HasDerivAt (fun x : ℝ => 1 + exp x * (x - 1)) (exp x * x) x := by
    convert ((Real.hasDerivAt_exp x).mul ((hasDerivAt_id' x).sub_const 1)).const_add 1 using 1
    ring
  rw [d.deriv]
  exact mul_pos (exp_pos x) xp

theorem heightTerm_hasDerivAt (τ r : ℝ) (hr : 0 < r) :
    HasDerivAt (heightTerm τ)
      (τ * exp (τ*r) + (1 + exp (τ*r) * (τ*r - 1)) / r^2) r := by
  have h := hasDerivAt_id' r
  have e := (h.const_mul τ).exp
  unfold heightTerm
  convert (((h.const_add 1).mul e).sub_const 1).div h hr.ne' using 1
  dsimp
  field_simp
  ring

theorem heightTerm_deriv_pos (τ r : ℝ) (hτ : 0 < τ) (hr : 0 < r) :
    0 < deriv (heightTerm τ) r := by
  rw [(heightTerm_hasDerivAt τ r hr).deriv]
  have hp := mul_pos hτ hr
  have h : 0 < 1 + exp (τ*r) * (τ*r - 1) := by
    simpa using expCorrection (mem_Ici.mpr (le_refl (0 : ℝ))) (mem_Ici.mpr hp.le) hp
  positivity

theorem heightTerm_strictMono (τ : ℝ) (hτ : 0 < τ) :
    StrictMonoOn (heightTerm τ) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi _)
    (fun r hr => (heightTerm_hasDerivAt τ r hr).continuousAt.continuousWithinAt) ?_
  exact fun r hr => heightTerm_deriv_pos τ r hτ (interior_subset hr)

private lemma expCurvature (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ exp x * (x^2 - 2*x + 2) - 2 := by
  have h : 0 ≤ x^2 - 2*x + 2 := by nlinarith [sq_nonneg (x - 1)]
  have p := mul_le_mul_of_nonneg_right (Real.quadratic_le_exp_of_nonneg hx) h
  linarith [sq_nonneg (x^2)]

private lemma rateSlope (τ r : ℝ) (hr : 0 < r) :
    HasDerivAt (fun y : ℝ => τ * exp (τ*y) + (1 + exp (τ*y) * (τ*y - 1)) / y^2)
      (τ^2 * exp (τ*r) + (exp (τ*r) * ((τ*r)^2 - 2*(τ*r) + 2) - 2) / r^3) r := by
  have h := hasDerivAt_id' r
  have m := h.const_mul τ
  have e := m.exp
  convert (e.const_mul τ).add (((e.mul (m.sub_const 1)).const_add 1).div
    (h.pow 2) (pow_ne_zero 2 hr.ne')) using 1
  dsimp
  field_simp
  ring

theorem heightTerm_deriv_strictMono (τ : ℝ) (hτ : 0 < τ) :
    StrictMonoOn (deriv (heightTerm τ)) (Ioi 0) := by
  have h : StrictMonoOn
      (fun y : ℝ => τ * exp (τ*y) + (1 + exp (τ*y) * (τ*y - 1)) / y^2) (Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi _)
      (fun r hr => (rateSlope τ r hr).continuousAt.continuousWithinAt) ?_
    intro r hr
    have rp : 0 < r := interior_subset hr
    rw [(rateSlope τ r rp).deriv]
    exact add_pos_of_pos_of_nonneg (by positivity)
      (div_nonneg (expCurvature _ (mul_pos hτ rp).le) (by positivity))
  intro r hr s hs lt
  rw [(heightTerm_hasDerivAt τ r hr).deriv, (heightTerm_hasDerivAt τ s hs).deriv]
  exact h hr hs lt

theorem heightTerm_increases (r τ σ : ℝ) (hr : 0 < r) (hτ : 0 < τ) (lt : τ < σ) :
    heightTerm τ r < heightTerm σ r ∧
    deriv (heightTerm τ) r < deriv (heightTerm σ) r := by
  have p := mul_pos hτ hr
  have h := mul_lt_mul_of_pos_right lt hr
  have e := Real.exp_lt_exp.mpr h
  constructor
  · unfold heightTerm
    apply div_lt_div_of_pos_right _ hr
    gcongr
  · rw [(heightTerm_hasDerivAt τ r hr).deriv, (heightTerm_hasDerivAt σ r hr).deriv]
    have c := expCorrection (mem_Ici.mpr p.le) (mem_Ici.mpr (p.trans h).le) h
    apply add_lt_add _ (div_lt_div_of_pos_right c (by positivity))
    exact (mul_lt_mul_of_pos_left e hτ).trans (mul_lt_mul_of_pos_right lt (exp_pos _))

end OptimalQuartetRates
