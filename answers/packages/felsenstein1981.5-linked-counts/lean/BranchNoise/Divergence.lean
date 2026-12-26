module
public import BranchNoise.Root
@[expose] public noncomputable section
namespace BranchNoise
open Finset Filter Topology Real
open scoped Classical

theorem path (x : ℝ) (hx : 0 ≤ x) (t : ℝ) :
    daughter x 0 = 1 ∧ HasDerivAt (daughter x) (1-(1+x/2)*daughter x t) t := by
  have pd : 0 < 2+x := by positivity
  constructor
  · simp [daughter, pd.ne']
  have h := ((((hasDerivAt_id' t).const_mul (-(1+x/2))).exp.const_mul x).const_add 2).div_const (2+x)
  convert h using 1
  · rfl
  unfold daughter
  field_simp
  ring

theorem elapsed (x : ℝ) (hx : 0 < x) :
    StrictAnti (fun t => mix x (daughter x t)) := by
  intro a b h
  have e : exp (-(1+x/2)*b) < exp (-(1+x/2)*a) := by
    rw [Real.exp_lt_exp]
    exact mul_lt_mul_of_neg_left h (by linarith)
  have l : daughter x b < daughter x a := by
    unfold daughter
    exact div_lt_div_of_pos_right (by gcongr) (by positivity)
  have p : 0 < daughter x b := by unfold daughter; positivity
  unfold mix
  apply div_lt_div_of_pos_right _ (determinant x hx.le)
  gcongr

theorem isolated (x : ℝ) (hx : 0 ≤ x) :
    mix x (daughter x 0) = equilibrium x ∧
    Tendsto (fun t => mix x (daughter x t)) atTop (𝓝 (mix x (2/(2+x)))) := by
  constructor
  · rw [(path x hx 0).1]
    unfold mix equilibrium
    ring
  have h : Tendsto (fun t => exp (-(1+x/2)*t)) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    exact tendsto_id.const_mul_atTop_of_neg (by linarith : -(1+x/2) < 0)
  have d : Tendsto (daughter x) atTop (𝓝 (2/(2+x))) := by
    unfold daughter
    simpa only [mul_zero, add_zero] using ((h.const_mul x).const_add 2).div_const (2+x)
  unfold mix
  exact ((tendsto_const_nhds.add (d.const_mul 4)).add
    ((d.pow 2).const_mul (10+x))).div_const _

theorem values (t : ℝ) :
    mix 0 (daughter 0 t) = 1 ∧ mix 2 (daughter 2 0) = 5/12 ∧
    Tendsto (fun s => mix 2 (daughter 2 s)) atTop (𝓝 (3/16)) := by
  refine ⟨by norm_num [mix, D, daughter], by norm_num [mix,D,daughter], ?_⟩
  convert (isolated 2 (by norm_num)).2 using 2
  norm_num [mix,D]

end BranchNoise
