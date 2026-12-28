module

public import QuartetCalibration.AliasDefs

@[expose] public section
namespace QuartetCalibration

open Finset Function

theorem signed_difference (n : ℕ) (f : ℝ → ℝ) :
    sideValue n (evenSide n) f - sideValue n (oddSide n) f = (fwdDiff (1 : ℝ))^[n] f 0 := by
  rw [fwdDiff_iter_eq_sum_shift]
  unfold sideValue
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : Even (n-i)
  · simp [h, evenSide, oddSide,h.neg_one_pow,nsmul_eq_mul]
  · simp [h,evenSide,oddSide,(Nat.not_even_iff_odd.mp h).neg_one_pow,nsmul_eq_mul]

theorem moment_match (n : ℕ) (P : Polynomial ℝ) (hP : P.natDegree < n) :
    sideValue n (evenSide n) P.eval = sideValue n (oddSide n) P.eval := by
  rw [← sub_eq_zero, signed_difference, Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hP]
  rfl

theorem side_masses (m : ℕ) :
    (∑ k ∈ range (m+2), evenSide (m+1) k) = 2^m ∧
    (∑ k ∈ range (m+2), oddSide (m+1) k) = 2^m ∧
    ∀ k, 0 ≤ evenSide (m+1) k ∧ 0 ≤ oddSide (m+1) k := by
  have eq := moment_match (m+1) 1 (by simp)
  simp only [sideValue,Polynomial.eval_one,mul_one] at eq
  have tot : (∑ k ∈ range (m+2), evenSide (m+1) k) +
      (∑ k ∈ range (m+2), oddSide (m+1) k) = 2^(m+1) := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ k ∈ range (m+2), ((m+1).choose k : ℝ) := by
        apply sum_congr rfl
        intro i _
        unfold evenSide oddSide
        split <;> simp
      _ = _ := by exact_mod_cast Nat.sum_range_choose (m+1)
  rw [pow_succ] at tot
  refine ⟨by linarith,by linarith,?_⟩
  intro k
  unfold evenSide oddSide
  split <;> constructor <;> positivity

theorem power_difference_nonneg (n j : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ (fwdDiff (1 : ℝ))^[n] (fun r : ℝ => r ^ j) x := by
  induction n generalizing j with
  | zero => exact pow_nonneg hx _
  | succ n ih =>
    have expand : (fwdDiff (1 : ℝ) fun (r : ℝ) => r ^ j) =
        ∑ i ∈ range j, j.choose i • fun r : ℝ => r ^ i := by
      ext r
      simp [nsmul_eq_mul,fwdDiff,add_pow,sum_range_succ,mul_comm]
    rw [iterate_succ_apply,expand,fwdDiff_iter_finsetSum,Finset.sum_apply]
    apply sum_nonneg
    intro i _
    rw [fwdDiff_iter_const_smul,Pi.smul_apply,nsmul_eq_mul]
    exact mul_nonneg (by positivity) (ih _)

theorem series_differences (n : ℕ) (h x : ℝ) (hh : 0 < h) (hx : 0 ≤ x)
    (cap : h * (x+n) < 1) :
    HasSum (fun j : ℕ => (fwdDiff (1 : ℝ))^[n] (fun r : ℝ => (h*r)^(j+1) / ((j:ℝ)+1)) x)
      ((fwdDiff (1 : ℝ))^[n] (logCurve h) x) := by
  induction n generalizing x with
  | zero =>
    have lt : |h*x| < 1 := by rw [abs_of_nonneg (by positivity)]; simpa using cap
    exact Real.hasSum_pow_div_log_of_abs_lt_one lt
  | succ n ih =>
    simp only [Nat.cast_succ] at cap
    have a := ih (x+1) (by linarith) (by linarith)
    have b := ih x hx (by nlinarith)
    simpa only [iterate_succ_apply',fwdDiff] using a.sub b

theorem alias_gap (m : ℕ) (h : ℝ) (hh : 0 < h) (cap : h * (m+1) < 1) :
    h^(m+1) * m.factorial ≤
      sideValue (m+1) (evenSide (m+1)) (logCurve h) -
      sideValue (m+1) (oddSide (m+1)) (logCurve h) := by
  rw [signed_difference]
  have d := series_differences (m+1) h 0 hh le_rfl (by simpa using cap)
  have step (j : ℕ) : (fwdDiff (1 : ℝ))^[m+1] (fun r : ℝ => (h*r)^(j+1)/((j:ℝ)+1)) 0 =
      (h^(j+1)/((j:ℝ)+1)) * (fwdDiff (1 : ℝ))^[m+1] (fun r : ℝ => r^(j+1)) 0 := by
    have eq : (fun r : ℝ => (h*r)^(j+1)/((j:ℝ)+1)) =
        (h^(j+1)/((j:ℝ)+1)) • (fun r : ℝ => r^(j+1)) := by
      ext x
      simp only [mul_pow,Pi.smul_apply,smul_eq_mul]
      ring
    rw [eq,fwdDiff_iter_const_smul,Pi.smul_apply,smul_eq_mul]
  rw [← d.tsum_eq]
  apply le_trans _ (d.summable.le_tsum m ?_)
  · rw [step,fwdDiff_iter_eq_factorial,Nat.factorial_succ]
    simp only [Nat.cast_mul,Nat.cast_succ,Pi.natCast_apply]
    field_simp
    exact le_rfl
  · intro i _
    rw [step]
    exact mul_nonneg (by positivity) (power_difference_nonneg _ _ _ le_rfl)

theorem word_match (m l : ℕ) (hl : l ≤ m) (a b : Fin l → ℝ) :
    sideValue (m+1) (evenSide (m+1)) (fun x => ∏ i, (a i + b i*x)) =
      sideValue (m+1) (oddSide (m+1)) (fun x => ∏ i, (a i + b i*x)) := by
  let p (i : Fin l) := Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X
  have le (i) : (p i).natDegree ≤ 1 := by
    apply (Polynomial.natDegree_add_le _ _).trans
    exact max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))
  have lt : (∏ i, p i).natDegree < m+1 := by
    apply Nat.lt_succ_of_le
    apply (Polynomial.natDegree_prod_le _ _).trans
    exact (sum_le_sum fun i _ => le i).trans (by simpa using hl)
  have e : (∏ i, p i).eval = (fun x => ∏ i, (a i + b i*x)) := by
    ext x
    simp [Polynomial.eval_prod,p]
  rw [← e]
  exact moment_match _ _ lt

theorem unavoidable_error (m : ℕ) (h : ℝ) (hh : 0 < h) (cap : h * (m+1) < 1)
    (t : ℝ) :
    h^(m+1) * m.factorial / (2 * 2^m) ≤
      max |sideValue (m+1) (evenSide (m+1)) (logCurve h) / 2^m - t|
          |sideValue (m+1) (oddSide (m+1)) (logCurve h) / 2^m - t| := by
  have b := div_le_div_of_nonneg_right (alias_gap m h hh cap) (show (0:ℝ) ≤ 2^m by positivity)
  rw [sub_div] at b
  rw [mul_comm 2, ← div_div]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  generalize sideValue (m+1) (evenSide (m+1)) (logCurve h) / 2^m = u at *
  generalize sideValue (m+1) (oddSide (m+1)) (logCurve h) / 2^m = v at *
  have hu := (le_abs_self (u-t)).trans (le_max_left |u-t| |v-t|)
  have hv := (neg_le_abs (v-t)).trans (le_max_right |u-t| |v-t|)
  linarith

end QuartetCalibration
