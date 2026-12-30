module

public import SweepTracts.SmallReach

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

private theorem survival_eqn (d : ℝ) (k : Fin 4) :
    let y := smallSurvival (Real.exp (-d))
    HasDerivAt (fun d => smallSurvival (Real.exp (-d)) k)
      (-(k.val * (y k - y (k-1)) + (3-k.val:ℝ) * (y k - y (k+1)))) d := by
  have he := (hasDerivAt_id' d).neg.exp.fun_pow 2
  have hg := (((he.const_sub 1).fun_pow k.val).fun_mul
    ((he.const_add 1).fun_pow (3-k.val))).div_const 8
  convert hg using 1 <;> try rfl
  fin_cases k <;> norm_num [smallSurvival,Fin.val_add,Fin.val_sub] <;> ring

private theorem root_eqn (d : ℝ) (r : Fin 3) (j : Bool) :
    let g := smallRoot (Real.exp (-d))
    HasDerivAt (fun d => smallRoot (Real.exp (-d)) r j)
      (-(1/2 * (g r j - g 0 j) + (g r j - g 1 j) + 1/2 * (g r j - g 2 j) +
      (if j then 2/3 else 1/3) * (g r j - g r (!j)))) d := by
  have he := (hasDerivAt_id' d).neg.exp
  have h₁ := ((he.fun_pow 2).mul_const
    (if r = 0 then -2/3 else if r = 1 then 1/3 else (0:ℝ))).const_add (2/3)
  have h₂ := (he.fun_mul ((((he.fun_pow 2).mul_const
    (if r = 2 then 3 else (-1:ℝ))).const_add 1).div_const 4)).mul_const
    ((if j then 0 else (1:ℝ)) - 2/3)
  convert (h₁.fun_add h₂) using 1 <;> try rfl
  fin_cases r <;> cases j <;> norm_num [smallRoot] <;> ring

/-- `prop:small` Initial condition and differential equation of the agreement profile. -/
theorem small_evolution (s : SmallState) (d : ℝ) :
    smallProfile 1 s = score smallGood s ∧
    HasDerivAt (fun d => smallProfile (Real.exp (-d)) s)
      (-lap smallRate (smallProfile (Real.exp (-d))) s) d := by
  obtain ⟨k,r,j⟩ := s
  constructor
  · fin_cases k <;> fin_cases r <;> cases j <;>
      norm_num [smallProfile,smallSurvival,smallRoot,score,smallGood]
  · rw [small_lap]
    convert ((survival_eqn d k).fun_mul (root_eqn d r j)).const_sub 1 using 1 <;> try rfl
    unfold smallProfile
    ring

end SweepTracts
