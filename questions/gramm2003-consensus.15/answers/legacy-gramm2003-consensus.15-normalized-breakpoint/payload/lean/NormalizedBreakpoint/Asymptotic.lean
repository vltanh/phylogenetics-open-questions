module
public import NormalizedBreakpoint.Median
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public section
open Filter Topology Real
namespace NormalizedBreakpoint

/-- Theorem 3. The second-order correction to k log(c_k)/2 along every divergent
sequence of input counts; t is that half-scaled logarithm. -/
theorem second_order (k t : ℕ → ℝ) (hk : ∀ n, 3 ≤ k n) (diverge : Tendsto k atTop atTop)
    (root : ∀ n, mass (k n) (2*t n/k n) = 1) :
    Tendsto (fun n => t n - log (k n) + log (log (k n)) + log 2) atTop (𝓝 0) := by
  have kp (n) : 0 < k n := lt_of_lt_of_le (by norm_num) (hk n)
  have Lp (n) : 0 < log (k n) := lt_of_lt_of_le (by norm_num) (log_lower (hk n))
  have bounds (n) := root_bounds (hk n) (root n)
  have low (n) : (1/4:ℝ)*log (k n) ≤ t n := by
    have h := (bounds n).1
    field_simp [kp n] at h
    linarith
  have tp (n) : 0 < t n := lt_of_lt_of_le (by have := Lp n; positivity) (low n)
  have topL := tendsto_log_atTop.comp diverge
  have topt : Tendsto t atTop atTop :=
    tendsto_atTop_mono low (Tendsto.const_mul_atTop (by norm_num) topL)
  let z (n : ℕ) := 2*t n/k n
  have zeroz : Tendsto z atTop (𝓝 0) := by
    apply squeeze_zero (fun n => by have := tp n; have := kp n; positivity)
      (fun n => (bounds n).2)
    have h := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp diverge).const_mul 4
    simpa [Function.comp_def,mul_div_assoc] using h
  have frac : Tendsto (fun n => 1-2/k n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (diverge.const_div_atTop 2)
  have topf := Tendsto.pos_mul_atTop (by norm_num : (0:ℝ)<1) frac topt
  have small : Tendsto (fun n => exp (-(1-2/k n)*t n)) atTop (𝓝 0) := by
    apply (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp topf)).congr
    intro n
    change exp (-((1-2/k n)*t n)) = _
    rw [neg_mul]
  have zz : Tendsto (fun n => z n*exp (t n)) atTop (𝓝 1) := by
    have upper := (zeroz.const_add 1).mul (small.const_add 1)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using upper) (fun n => (exp_squeeze (hk n) (tp n).le (root n)).1)
      (fun n => (exp_squeeze (hk n) (tp n).le (root n)).2)
  let w (n : ℕ) := log (z n * exp (t n))
  have zerow : Tendsto w atTop (𝓝 0) := by
    simpa [w] using zz.log one_ne_zero
  have val (n) : w n = log 2 + log (t n) - log (k n) + t n := by
    have zpos : 0 < z n := by dsimp [z]; have := tp n; have := kp n; positivity
    dsimp [w]
    rw [log_mul zpos.ne' (exp_pos _).ne',log_exp]
    dsimp [z]
    rw [log_div (by have := tp n; positivity) (kp n).ne', log_mul (by norm_num) (tp n).ne']
  have tmp := (zerow.sub_const (log 2)).div_atTop topL
  have oneA : Tendsto (fun n => (t n+log (t n))/log (k n)) atTop (𝓝 1) := by
    have h := tmp.const_add 1
    simp only [add_zero] at h
    apply h.congr
    intro n
    dsimp [Function.comp_def]; rw [val n]; field_simp [(Lp n).ne']; ring
  have oneB : Tendsto (fun n => 1 + log (t n)/t n) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp topt).const_add 1
  have ratio : Tendsto (fun n => t n/log (k n)) atTop (𝓝 1) := by
    have tmp' := oneA.div oneB one_ne_zero
    simp only [div_one] at tmp'
    apply tmp'.congr'
    filter_upwards [topt.eventually_ge_atTop 1] with n hn
    have htlog := log_nonneg hn
    change ((t n+log (t n))/log (k n))/(1+log (t n)/t n) = t n/log (k n)
    field_simp [(tp n).ne', (Lp n).ne', show t n+log (t n) ≠ 0 by linarith]
  have rr := zerow.sub (ratio.log one_ne_zero)
  simp only [log_one, sub_zero] at rr
  apply rr.congr
  intro n
  rw [val n,log_div (tp n).ne' (Lp n).ne']
  ring

end NormalizedBreakpoint
