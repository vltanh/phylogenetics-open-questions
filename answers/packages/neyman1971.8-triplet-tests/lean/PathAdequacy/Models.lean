module
public import PathAdequacy.Minors
public import PathAdequacy.Reset
import Mathlib.Tactic
@[expose] public noncomputable section
namespace PathAdequacy
open Finset
open scoped Classical

variable {n m : ℕ}

theorem uniform_mismatch (v w : ℝ) (i j : Fin n) (ne : i ≠ j) :
    (∑ k, (1 / (n:ℝ)) * reset n v k i * reset n w k j) =
      (1 - v*w) / (n:ℝ)^2 := by
  have e (k : Fin n) : reset n v k i = reset n v i k := by simp [reset,eq_comm]
  simp_rw [e,mul_assoc]
  rw [← mul_sum, reset_mul]
  simp only [reset,ite_eq_right ne,add_zero]
  ring

theorem path_balance (p f r : ℕ → ℝ)
    (start : p 0*f 0 = p 1*r 1)
    (mid : ∀ i, i+2 < n →
      p i*f i + p (i+2)*r (i+2) = p (i+1)*(f (i+1)+r (i+1)))
    (i : ℕ) (hi : i+1 < n) (nz : r (i+1) ≠ 0) :
    p (i+1) = p i*f i / r (i+1) := by
  apply (eq_div_iff nz).mpr
  clear nz
  induction i with
  | zero => exact start.symm
  | succ i ih => linarith only [mid i hi,ih (by omega)]

theorem geometric (p : ℕ → ℝ) (f r : ℝ)
    (step : ∀ i, i+1 < n → p (i+1) = p i*f/r)
    (i : ℕ) (hi : i < n) :
    p i = p 0 * (f/r)^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [step i hi,ih (by omega),pow_succ]
    ring

theorem counterexample : ∃ a b c u v w z : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a+b+c = 1 ∧
    0 < u ∧ 0 < v ∧ v < w ∧ 0 < z ∧
    a*u = b*v ∧ b*w = c*z ∧ b < a ∧ b < c := by
  exact ⟨1/3,1/6,1/2,1,2,3,1,by norm_num⟩

theorem wag_excluded (Q : Mat n) (band : Band Q)
    (a r d : Fin n) (ar : a ≠ r) (ad : a ≠ d) (rd : r ≠ d) (scale : ℝ) (p : 0 < scale) :
    ¬(Q a r = scale * 0.551571 * 0.043972 ∧
      Q a d = scale * 0.509848 * 0.0390894 ∧
      Q r d = scale * 0.635346 * 0.0390894) := by
  rintro ⟨x,y,z⟩
  have near (i j : Fin n) (h : 0 < Q i j) : i.val ≤ j.val+1 ∧ j.val ≤ i.val+1 := by
    have hn : ¬(i.val+1 < j.val ∨ j.val+1 < i.val) :=
      fun e => h.ne' (band.2 i j e)
    omega
  have ar' := near a r (by rw [x]; positivity)
  have ad' := near a d (by rw [y]; positivity)
  have rd' := near r d (by rw [z]; positivity)
  omega

theorem yang_comparisons :
    (-(40448.55:ℝ)) - (-42774.51) = 2325.96 ∧
    (-(36372.15:ℝ)) - (-40448.55) = 4076.40 ∧
    (-(40611.30:ℝ)) - (-42774.51) = 2163.21 := by
  norm_num

end PathAdequacy
