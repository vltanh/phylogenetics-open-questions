module
public import Extremum
public import Mathlib.Analysis.SpecificLimits.Fibonacci
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section
namespace FitchExtremum.Dyadic
open Profiles Real Filter
open scoped Topology goldenRatio

noncomputable def exponent : ℝ := Real.logb 2 φ
noncomputable def constant : ℝ := φ^2 / Real.sqrt 5

theorem two_rpow : (2:ℝ)^exponent=φ := Real.rpow_logb (by norm_num) (by norm_num) goldenRatio_pos
theorem exponent_range : 0<exponent ∧ exponent<1 := by
  refine ⟨Real.logb_pos (by norm_num) one_lt_goldenRatio,?_⟩
  rw [←Real.rpow_lt_rpow_left_iff (by norm_num : (1:ℝ)<2),two_rpow,Real.rpow_one]
  exact goldenRatio_lt_two

theorem power_scale (j:ℕ) : ((2:ℝ)^j)^exponent=φ^j := by
  rw [←two_rpow,←Real.rpow_natCast,←Real.rpow_mul (by norm_num),mul_comm,Real.rpow_mul (by norm_num),Real.rpow_natCast]

theorem ratio_small : |ψ / φ|<1 := by
  rw [abs_div, div_lt_one (by positivity),abs_of_pos goldenRatio_pos,abs_lt]
  ring_nf
  bound

theorem fib_scaled (k:ℕ) : Tendsto (fun j:ℕ=>(Nat.fib (j+k):ℝ)/φ^j) atTop (𝓝 (φ^k/Real.sqrt 5)) := by
  have h:=tendsto_pow_atTop_nhds_zero_of_abs_lt_one ratio_small
  have eq (j:ℕ) : (Nat.fib (j+k):ℝ)/φ^j=(φ^k-ψ^k*(ψ/φ)^j)/Real.sqrt 5 := by
    rw [coe_fib_eq,pow_add φ j k,pow_add ψ j k,div_pow ψ φ j]
    have algebra (a b c d e:ℝ) (ha:a≠0) (he:e≠0) : (a*b-c*d)/e/a=(b-d*(c/a))/e := by
      field_simp
    exact algebra _ _ _ _ _ (pow_ne_zero _ goldenRatio_ne_zero) (by positivity)
  simp_rw [eq]
  simpa using (tendsto_const_nhds (x:=φ^k) |>.sub (h.const_mul (ψ^k))).div_const (Real.sqrt 5)

variable {α:Type*} [Fintype α] [DecidableEq α]

theorem dyadic_limit (a:α) (hr:Fintype.card α=2) :
    Tendsto (fun j:ℕ=>(extremum a (2^j):ℝ)/φ^j) atTop (𝓝 constant) := by
  simp only [literal_extremum a hr];exact fib_scaled 2

/-- The affine bound in its interpolation form. No rounding is required. -/
theorem interpolation (a:α) (hr:Fintype.card α=2) (n j:ℕ) (hn:0<n) (θ:ℝ) (sz:(n:ℝ)=(1+θ)*2^j) :
    (extremum a n:ℝ) ≤ (1-θ)*(Nat.fib (j+2):ℝ)+θ*(Nat.fib (j+3):ℝ) := by
  obtain ⟨_,t,num,_,worst⟩:=sharp_extremum a n hn
  obtain ⟨c,msg,atmin⟩:=minimum_attained a t
  have bound:= (worst c msg).trans (atmin.le.trans (binary_cost a hr t).le)
  have q:=(Nat.mul_le_mul_left (2^j) bound).trans (supporting_lines j t).1
  rw [num] at q
  have qr : (2:ℝ)^j*extremum a n ≤ 2^j*Nat.fib j+Nat.fib (j+1)*n := by exact_mod_cast q
  rw [sz] at qr
  have F0: (Nat.fib (j+2):ℝ)=Nat.fib j+Nat.fib (j+1):=by exact_mod_cast (Nat.fib_add_two (n:=j))
  have F1: (Nat.fib (j+3):ℝ)=Nat.fib (j+1)+Nat.fib (j+2):=by exact_mod_cast (Nat.fib_add_two (n:=j+1))
  rw [F1,F0]
  apply (le_of_mul_le_mul_left (a:=(2:ℝ)^j) _ (by positivity))
  nlinarith only [qr]

theorem chord_strict {θ:ℝ} (pos:0<θ) (small:θ<1) :
    (1-θ)+θ*φ < (1+θ)^exponent := by
  have conc:=(Real.strictConcaveOn_rpow exponent_range.1 exponent_range.2).2
  have h:=conc (x:=1) (by simp) (y:=2) (by simp) (by norm_num) (a:=1-θ) (b:=θ) (by linarith) pos (by ring)
  simp only [smul_eq_mul,Real.one_rpow,two_rpow,mul_one] at h
  convert h using 1;congr 1;ring

theorem chord_le {θ:ℝ} (lo:0≤θ) (hi:θ≤1) : (1-θ)+θ*φ ≤ (1+θ)^exponent := by
  rcases lo.eq_or_lt with eq|pos
  · simp [←eq]
  rcases hi.eq_or_lt with eq|small
  · simp [eq,two_rpow,show (1:ℝ)+1=2 by norm_num]
  exact (chord_strict pos small).le

end FitchExtremum.Dyadic
