module

public import ConcatenationNNI.Defs

/-! Scalar transfer from the published likelihood/parsimony inequalities. The inequalities
are explicit hypotheses: this module neither defines an MSC probability space nor assumes its
concentration theorem as a project axiom. -/

@[expose] public section

noncomputable section
namespace ConcatenationNNI

/-- Paper Lemma 5.1: use the SAME trial value q0=PZ/c for the lower and upper comparisons.
This prevents the logarithmic ratio term that appears if the upper trial value is PY/c. -/
theorem same_trial_separation (n r c PZ PY nu LZ LY : ℝ)
    (hc : 0 < c) (hr : 1 < r) (hPZ : 0 < PZ) (hq : PZ/c < 1)
    (hlo : -PZ * Real.log (PZ / ((r-1)*c)) - nu*n*Real.log r ≤ LZ)
    (hup : LY ≤ -PY * Real.log ((PZ/c)/(r-1)) - 2*n*Real.log (1-PZ/c)) :
    -(PZ-PY)*Real.log (PZ/((r-1)*c)) + 2*n*Real.log (1-PZ/c) -
      nu*n*Real.log r ≤ LZ-LY := by
  have heq : (PZ/c)/(r-1) = PZ/((r-1)*c) := by
    rw [div_div, mul_comm c (r-1)]
  rw [heq] at hup
  nlinarith only [hlo, hup]

theorem log_one_sub_lower {q : ℝ} (hq : 0 ≤ q) (hqhalf : q ≤ 1/2) :
    -2*q ≤ Real.log (1-q) := by
  have hpos : 0 < 1-q := by linarith
  have hquad : 0 ≤ q*(1-2*q) := mul_nonneg hq (by linarith)
  have hinv : 1/(1-q) ≤ 1+2*q := (div_le_iff₀ hpos).2 (by nlinarith)
  have hlog := Real.one_sub_inv_le_log_of_pos hpos
  rw [← one_div] at hlog
  linarith

/-- Paper Theorem 5.2: a positive order-theta parsimony gap beats all order-theta errors
after the logarithmic likelihood comparison. This is a deterministic numerical theorem. -/
theorem likelihood_gap_lower_bound
    (n r c PZ PY nu LZ LY theta g M V : ℝ)
    (hn : 0 ≤ n) (hr : 2 ≤ r) (hc : 1/2 ≤ c)
    (htheta : 0 < theta) (hg : 0 < g) (hM : 0 < M) (hV : 0 ≤ V)
    (hPZ : 0 < PZ) (hscore : PZ ≤ M*theta)
    (hgap : g*theta ≤ PZ-PY) (hnu : nu ≤ V*theta)
    (hsmall : 2*M*theta ≤ 1/2)
    (hlo : -PZ * Real.log (PZ / ((r-1)*c)) - nu*n*Real.log r ≤ LZ)
    (hup : LY ≤ -PY * Real.log ((PZ/c)/(r-1)) - 2*n*Real.log (1-PZ/c)) :
    theta * (g*Real.log (1/(2*M*theta)) - 8*n*M - V*n*Real.log r) ≤ LZ-LY := by
  have hcpos : 0 < c := by linarith
  have hrpos : 0 < r-1 := by linarith
  have hMtheta : 0 < M*theta := mul_pos hM htheta
  have hqpos : 0 < PZ/c := div_pos hPZ hcpos
  have hqle : PZ/c ≤ 2*M*theta := by
    apply (div_le_iff₀ hcpos).2
    have hprod := mul_nonneg hMtheta.le (show 0 ≤ 2*c-1 by linarith)
    nlinarith only [hscore, hprod]
  have hqhalf : PZ/c ≤ 1/2 := hqle.trans hsmall
  have hzpos : 0 < PZ/((r-1)*c) := div_pos hPZ (mul_pos hrpos hcpos)
  have hzle : PZ/((r-1)*c) ≤ 2*M*theta := by
    calc
      PZ/((r-1)*c) = (PZ/c)/(r-1) := by rw [div_div, mul_comm c (r-1)]
      _ ≤ PZ/c := div_le_self hqpos.le (by linarith)
      _ ≤ 2*M*theta := hqle
  have hapos : 0 < 2*M*theta := by positivity
  have hlogupper := Real.log_le_log hzpos hzle
  have hloglower : Real.log (1/(2*M*theta)) ≤ -Real.log (PZ/((r-1)*c)) := by
    rw [one_div, Real.log_inv]
    linarith
  have hlognonneg : 0 ≤ Real.log (1/(2*M*theta)) := by
    rw [one_div, Real.log_inv]
    exact neg_nonneg.mpr (Real.log_nonpos hapos.le (by linarith))
  have hgapnonneg : 0 ≤ PZ-PY := (mul_pos hg htheta).le.trans hgap
  have hfirst := mul_le_mul hgap hloglower hlognonneg hgapnonneg
  have hlogone := log_one_sub_lower hqpos.le hqhalf
  have hsecond := mul_le_mul_of_nonneg_left hlogone (show 0 ≤ 2*n by positivity)
  have hqscaled := mul_le_mul_of_nonneg_left hqle (show 0 ≤ 4*n by positivity)
  have hlogr : 0 ≤ Real.log r := Real.log_nonneg (by linarith)
  have hthird := mul_le_mul_of_nonneg_right hnu (mul_nonneg hn hlogr)
  have hsep := same_trial_separation n r c PZ PY nu LZ LY
    hcpos (by linarith) hPZ (by linarith) hlo hup
  nlinarith only [hfirst, hsecond, hqscaled, hthird, hsep]

/-- Paper Theorem 5.2, strict form with an explicit logarithmic threshold. -/
theorem strict_likelihood_from_bounds
    (n r c PZ PY nu LZ LY theta g M V : ℝ)
    (hn : 0 ≤ n) (hr : 2 ≤ r) (hc : 1/2 ≤ c)
    (htheta : 0 < theta) (hg : 0 < g) (hM : 0 < M) (hV : 0 ≤ V)
    (hPZ : 0 < PZ) (hscore : PZ ≤ M*theta)
    (hgap : g*theta ≤ PZ-PY) (hnu : nu ≤ V*theta)
    (hsmall : 2*M*theta ≤ 1/2)
    (hlo : -PZ * Real.log (PZ / ((r-1)*c)) - nu*n*Real.log r ≤ LZ)
    (hup : LY ≤ -PY * Real.log ((PZ/c)/(r-1)) - 2*n*Real.log (1-PZ/c))
    (hthreshold : 8*n*M + V*n*Real.log r < g*Real.log (1/(2*M*theta))) :
    LY < LZ := by
  have hbound := likelihood_gap_lower_bound n r c PZ PY nu LZ LY theta g M V
    hn hr hc htheta hg hM hV hPZ hscore hgap hnu hsmall hlo hup
  have hpositive : 0 < theta *
      (g*Real.log (1/(2*M*theta)) - 8*n*M - V*n*Real.log r) :=
    mul_pos htheta (by linarith)
  linarith

end ConcatenationNNI
