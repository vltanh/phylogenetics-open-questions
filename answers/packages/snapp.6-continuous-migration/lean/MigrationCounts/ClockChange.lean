module

public import MigrationCounts.Poisson

@[expose] public noncomputable section

namespace MigrationCounts
open Finset

variable {D : Type*} [Fintype D] [DecidableEq D]
variable {R : Rates D} {n : ℕ} (C : Clock R n)

def tick (R : Rates D) (c : ℝ) : Module.End ℝ (Payoff D) where
  toFun f := c • step R c f
  map_add' f g := by rw [show step R c (f + g) = step R c f + step R c g
    from step_add R c f g, smul_add]
  map_smul' a f := by
    rw [show step R c (a • f) = a • step R c f from step_mul R c a f]
    exact smul_comm _ _ _

theorem tick_pow (R : Rates D) (c : ℝ) (k : ℕ) (f : Payoff D) (x : Counts D) :
    (tick R c ^ k) f x = c ^ k * chain R c k f x := by
  induction k generalizing x with
  | zero => simp [chain]
  | succ k ih =>
    have he : (tick R c ^ k) f = fun y => c ^ k * chain R c k f y := funext ih
    rw [pow_succ', mul_apply_eq_comp, he]
    change c * step R c _ x = _
    rw [step_mul, chain, chain, Function.iterate_succ_apply', pow_succ', mul_assoc]

theorem tick_eq (R : Rates D) (c : ℝ) (hc : 0 < c) (f : Payoff D) (x : Counts D) :
    tick R c f x = c * f x + generator R f x := by
  change c * step R c f x = _
  rw [first_event, mul_div_cancel₀ _ hc.ne']

theorem expand_ticks (R : Rates D) (c d : ℝ) (hc : 0 < c) (hd : 0 < c + d)
    (k : ℕ) (f : Payoff D) (x : Counts D) :
    (c + d)^k * chain R (c + d) k f x =
    ∑ j ∈ range (k+1), c^j * chain R c j f x * d^(k-j) * k.choose j := by
  let m := algebraMap ℝ (Module.End ℝ (Payoff D))
  have hadd : tick R (c+d) = tick R c + m d := by
    ext g y
    rw [LinearMap.add_apply, Pi.add_apply, tick_eq R _ hd, tick_eq R _ hc]
    change _ = _ + algebraMap ℝ (Module.End ℝ (Payoff D)) d g y
    rw [Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self,
      Pi.smul_apply, smul_eq_mul]
    ring
  have hm : Commute (tick R c) (m d) := (Algebra.commutes d _).symm
  rw [← tick_pow, hadd, hm.add_pow, LinearMap.sum_apply, Finset.sum_apply]
  apply sum_congr rfl
  intro j _
  rw [mul_apply_eq_comp, mul_apply_eq_comp, natCast_apply_eq_smul, ← map_pow]
  dsimp [m]
  rw [map_smul, map_nsmul, Pi.smul_apply, Pi.smul_apply, tick_pow, smul_eq_mul, nsmul_eq_mul]
  ring

theorem tick_convolution (R : Rates D) (c d : ℝ) (hc : 0 < c) (hd : 0 < c + d)
    (t : ℝ) (f : Payoff D) (x : Counts D) (k : ℕ) :
    wt ((c+d)*t) k * chain R (c+d) k f x =
    ∑ j ∈ range (k+1), wt (c*t) j * chain R c j f x * wt (d*t) (k-j) := by
  rw [show wt ((c+d)*t) k * chain R (c+d) k f x =
      wt t k * ((c+d)^k * chain R (c+d) k f x) by unfold wt; rw [mul_pow]; ring,
    expand_ticks R c d hc hd, mul_sum]
  apply sum_congr rfl
  intro j hj
  have h : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
  have hf : (k.choose j : ℝ) * j.factorial * (k-j).factorial = k.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  have ht : t^k = t^j * t^(k-j) := by rw [← pow_add, Nat.add_sub_of_le h]
  unfold wt
  rw [ht, mul_pow, mul_pow]
  field_simp
  rw [← hf]
  ring

theorem pad_epoch (t : ℝ) (ht : 0 ≤ t) (d : ℝ) (hd : 0 ≤ d) (f : Payoff D)
    (hf : RangeAt n f) (x : Counts D) (hx : size x ≤ n) :
    epoch R (C.rate + d) t f x = epoch R C.rate t f x := by
  have hr := fun k => chain_range C _ hf k x hx
  have hs := weighted (mul_nonneg C.positive.le ht) _ hr
  have htick := weights (d*t)
  have h₁ : 0 ≤ fun k => wt (C.rate*t) k * chain R C.rate k f x :=
    fun k => mul_nonneg (wt_nn (mul_nonneg C.positive.le ht) k) (hr k).1
  have h₂ : 0 ≤ wt (d*t) := wt_nn (mul_nonneg hd ht)
  have hm := hs.tsum_mul_tsum_eq_tsum_sum_range htick.summable
    (hs.mul_of_nonneg htick.summable h₁ h₂)
  rw [htick.tsum_eq] at hm
  unfold epoch blend
  simp_rw [tick_convolution R C.rate d C.positive (add_pos_of_pos_of_nonneg C.positive hd)]
  rw [← hm, add_mul, Real.exp_add, mul_div_mul_right _ _ (Real.exp_pos _).ne']

theorem change_clock (C' : Clock R n) (t : ℝ) (ht : 0 ≤ t) (f : Payoff D)
    (hf : RangeAt n f) (x : Counts D) (hx : size x ≤ n) :
    epoch R C.rate t f x = epoch R C'.rate t f x := by
  rw [← pad_epoch C t ht C'.rate C'.positive.le _ hf _ hx,
    ← pad_epoch C' t ht C.rate C.positive.le _ hf _ hx, add_comm C.rate]

end MigrationCounts
