module

public import WholeGeneML.Blend

set_option autoImplicit false

@[expose] public section

namespace WholeGeneML
noncomputable section
open Finset
open scoped Classical

lemma mix_cont (d : ℕ) (b : ℕ → ℝ) :
    Continuous (fun y : ℝ × ℝ => mix d b y.1 y.2) := by
  induction d generalizing b with
  | zero => exact continuous_const
  | succ d ih =>
    exact (continuous_fst.mul (ih b)).add (continuous_snd.mul (ih _))

lemma scaled_mix (d : ℕ) (b : ℕ → ℝ) (t u : ℝ) :
    mix d b (Real.exp (-u) - Real.exp (-t)) (Real.exp (-t)) =
      Real.exp (-u)^d * mix d b (1-Real.exp (-(t-u))) (Real.exp (-(t-u))) := by
  rw [← mix_homogeneous, mul_sub, mul_one, ← Real.exp_add]
  rw [show -u + -(t-u) = -t by ring]

lemma primitive (d : ℕ) (b : ℕ → ℝ) (t u : ℝ) :
    HasDerivAt (fun v => -mix (d+1) b (Real.exp (-v)-Real.exp (-t)) (Real.exp (-t)))
      (Real.exp (-((↑(d+1):ℝ))*u) *
        ((d+1:ℝ)*mix d b (1-Real.exp (-(t-u))) (Real.exp (-(t-u))))) u := by
  have h := ((hasDerivAt_id' u).neg.exp.sub_const (Real.exp (-t)))
  have g := ((mix_derivative d b _ (Real.exp (-t))).comp u h).neg
  convert g using 1
  · rfl
  simp only [Pi.neg_apply]
  rw [scaled_mix,show -(↑(d+1):ℝ)*u=↑(d+1)*(-u) by ring,Real.exp_natCast_mul,pow_succ]
  ring

/-- `thm:bernstein` The first-event integral appends the no-event coefficient to a lower-degree Bernstein curve. -/
theorem Proof.integrate (d : ℕ) (b : ℕ → ℝ) (t : ℝ) :
    mix (d+1) b (1-Real.exp (-t)) (Real.exp (-t)) =
      Real.exp (-((↑(d+1):ℝ))*t) * b (d+1) +
      ∫ u in (0:ℝ)..t, Real.exp (-((↑(d+1):ℝ))*u) *
        ((d+1:ℝ) * mix d b (1-Real.exp (-(t-u))) (Real.exp (-(t-u)))) := by
  have h : Continuous (fun u : ℝ => Real.exp (-((↑(d+1):ℝ))*u) *
        ((d+1:ℝ) * mix d b (1-Real.exp (-(t-u))) (Real.exp (-(t-u))))) := by
    apply Continuous.mul (by fun_prop)
    apply Continuous.mul continuous_const
    exact (mix_cont d b).comp (show Continuous (fun u =>
      (1-Real.exp (-(t-u)), Real.exp (-(t-u)))) by fun_prop)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => primitive d b t u)
    (h.intervalIntegrable _ _)]
  rw [sub_self,mix_zero,neg_zero,Real.exp_zero,show -(↑(d+1):ℝ)*t=↑(d+1)*(-t) by ring,Real.exp_natCast_mul]
  ring

end
end WholeGeneML
