module

public import WickedForests.Defs

set_option autoImplicit false

@[expose] public noncomputable section

open Finset Filter
open scoped BigOperators Topology
namespace WickedForests.Grid
variable {σ : Type}

namespace Form

theorem value_product (ps : List (Form σ)) (x : σ → ℝ) :
    (product ps).value x = (ps.map (value x)).prod := by
  induction ps <;> simp_all [product, value]

theorem value_continuous (p : Form σ) : Continuous (fun x : σ → ℝ => p.value x) := by
  induction p with
  | const a => exact continuous_const
  | var i => exact continuous_apply i
  | add p q hp hq => exact hp.add hq
  | mul p q hp hq => exact hp.mul hq

theorem weight_pos (p : Form σ) : 0 < p.weight := by
  induction p <;> simp only [weight] <;> positivity

theorem abs_value (p : Form σ) {x : σ → ℝ} (hx : Cube x) :
    |p.value x| ≤ p.weight := by
  induction p with
  | const a =>
    simp only [value,weight, Nat.cast_add, Nat.cast_one, Nat.cast_natAbs, Int.cast_abs]
    exact le_add_of_nonneg_right zero_le_one
  | var i => simpa [value,weight,abs_of_nonneg (hx i).1] using (hx i).2
  | add p q hp hq =>
    simp only [value,weight,Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add hp hq)
  | mul p q hp hq =>
    simp only [value,weight,Nat.cast_mul,Nat.cast_ofNat,abs_mul]
    exact (mul_le_mul hp hq (abs_nonneg _) (Nat.cast_nonneg _)).trans (by
      have : 0 ≤ (p.weight:ℝ) * q.weight := by positivity
      linarith)

theorem value_close (p : Form σ) {x y : σ → ℝ} (hx : Cube x) (hy : Cube y)
    {d : ℝ} (hd : 0 ≤ d) (near : ∀ i, |x i - y i| ≤ d) :
    |p.value x - p.value y| ≤ p.weight * d := by
  induction p with
  | const a => simp only [value,sub_self,abs_zero]; positivity
  | var i => simpa [value,weight] using near i
  | add p q hp hq =>
    simp only [value,weight,Nat.cast_add,add_mul]
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add hp hq)
  | mul p q hp hq =>
    simp only [value,weight,Nat.cast_mul,Nat.cast_ofNat]
    rw [show p.value x * q.value x - p.value y * q.value y =
          (p.value x-p.value y)*q.value x + p.value y*(q.value x-q.value y) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    apply (add_le_add (mul_le_mul hp (q.abs_value hx) (abs_nonneg _) (by positivity))
      (mul_le_mul (p.abs_value hy) hq (abs_nonneg _) (by positivity))).trans
    exact le_of_eq (by ring)

variable [DecidableEq σ]

theorem degree_derivative (p : Form σ) (i : σ) : (p.derivative i).degree ≤ p.degree := by
  induction p <;> simp only [derivative,degree] <;> omega

theorem hasDeriv (p : Form σ) (x : σ → ℝ) (i : σ) :
    HasDerivAt (fun t => p.value (Function.update x i t)) ((p.derivative i).value x) (x i) := by
  induction p with
  | const a => simpa [value,derivative] using hasDerivAt_const (x i) (a:ℝ)
  | var j =>
    by_cases h : j = i
    · subst j
      simpa [value,derivative] using hasDerivAt_id' (x i)
    · simpa [value,derivative,h] using hasDerivAt_const (x i) (x j)
  | add p q hp hq => exact hp.add hq
  | mul p q hp hq =>
    simpa [value,derivative] using! hp.fun_mul hq

end Form
end WickedForests.Grid
