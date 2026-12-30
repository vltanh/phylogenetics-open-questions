import LeafVariance.Defs

namespace LeafVariance

/-- The central-binomial ratio (2n-2)!!/(2n-3)!! for positive n. -/
def pdaCentralRatio (n : ℕ) : ℚ :=
  ∏ k ∈ Finset.range (n-1), 2 * ((k : ℚ)+1) / (2*(k : ℚ)+1)

theorem pda_kernel_succ (r : ℤ) (n : ℕ) :
    coeffKernel r (n+1) = coeffKernel r n *
      ((4*(n : ℚ)+2*(r : ℚ))/((n : ℚ)+1)) := by
  simp [coeffKernel, Finset.prod_range_succ, div_mul_div_comm]

theorem pda_catalan_succ (n : ℕ) :
    catalanWeight (n+1) = catalanWeight n *
      ((4*(n : ℚ)-2)/((n : ℚ)+1)) := by
  unfold catalanWeight
  rw [pda_kernel_succ]
  norm_num <;> ring

theorem pda_catalan_pos (n : ℕ) (hn : 1 ≤ n) : 0 < catalanWeight n := by
  have all : ∀ m : ℕ, 0 < catalanWeight (m+1) := by
    intro m
    induction m with
    | zero => norm_num [catalanWeight, coeffKernel]
    | succ m ih =>
      rw [show m.succ+1=(m+1)+1 by omega, pda_catalan_succ]
      have hm : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
      have positive : (0 : ℚ) < 4*((m+1 : ℕ) : ℚ)-2 := by
        push_cast
        linarith
      exact mul_pos ih (div_pos positive (by positivity))
  simpa only [show n-1+1=n by omega] using all (n-1)

theorem pda_ratio_succ (n : ℕ) (hn : 1 ≤ n) :
    pdaCentralRatio (n+1) = pdaCentralRatio n *
      ((2*(n : ℚ))/(2*(n : ℚ)-1)) := by
  unfold pdaCentralRatio
  simp only [Nat.add_sub_cancel]
  have rangeEq : Finset.range n = Finset.range ((n-1)+1) := by congr 1; omega
  rw [rangeEq, Finset.prod_range_succ]
  have first : 2*(((n-1 : ℕ) : ℚ)+1)=2*(n : ℚ) := by
    rw [Nat.cast_sub hn]
    norm_num <;> ring
  have second : 2*((n-1 : ℕ) : ℚ)+1=2*(n : ℚ)-1 := by
    rw [Nat.cast_sub hn]
    norm_num <;> ring
  rw [first, second]

theorem pda_kernel_zero (n : ℕ) (hn : 1 ≤ n) : coeffKernel 0 n=0 := by
  have all : ∀ m : ℕ, coeffKernel 0 (m+1)=0 := by
    intro m
    induction m with
    | zero => norm_num [coeffKernel]
    | succ m ih =>
      rw [show m.succ+1=(m+1)+1 by omega, pda_kernel_succ, ih, zero_mul]
  simpa only [show n-1+1=n by omega] using all (n-1)

theorem pda_kernel_minus_one (n : ℕ) :
    coeffKernel (-1) n = -2*catalanWeight n := by
  unfold catalanWeight
  ring

/-- Fixed polynomial factors for the eleven coefficient kernels needed
by the second moment. The second argument is the rational leaf count. -/
def pdaFactor (r : ℕ) (x R : ℚ) : ℚ :=
  match r with
  | 1 => 4*x-2
  | 2 => 4*x*R
  | 3 => (4*x-2)*(2*x+1)
  | 4 => 4*x*R*(x+1)
  | 5 => (4*x-2)*(2*x+1)*(2*x+3)/3
  | 6 => 4*x*R*(x+1)*(x+2)/2
  | 7 => (4*x-2)*(2*x+1)*(2*x+3)*(2*x+5)/15
  | 8 => 4*x*R*(x+1)*(x+2)*(x+3)/6
  | 9 => (4*x-2)*(2*x+1)*(2*x+3)*(2*x+5)*(2*x+7)/105
  | 10 => 4*x*R*(x+1)*(x+2)*(x+3)*(x+4)/24
  | 11 => (4*x-2)*(2*x+1)*(2*x+3)*(2*x+5)*(2*x+7)*(2*x+9)/945
  | _ => 0

/-- This proves the coefficient-table simplification for every n; no
coefficient identities or asymptotic formulas are hypotheses. -/
theorem pda_kernel_factor (r n : ℕ) (hr : 1 ≤ r) (hr' : r ≤ 11) (hn : 1 ≤ n) :
    coeffKernel (r : ℤ) n =
      catalanWeight n * pdaFactor r (n : ℚ) (pdaCentralRatio n) := by
  have step (a : ℕ) (ha : 1 ≤ a)
      (hyp : coeffKernel (r : ℤ) a =
        catalanWeight a * pdaFactor r (a : ℚ) (pdaCentralRatio a)) :
      coeffKernel (r : ℤ) (a+1) =
        catalanWeight (a+1) * pdaFactor r ((a+1 : ℕ) : ℚ)
          (pdaCentralRatio (a+1)) := by
    rw [pda_kernel_succ, hyp, pda_catalan_succ, pda_ratio_succ a ha]
    have haQ : (1 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
    have den : (a : ℚ)+1 ≠ 0 := by linarith
    have odd : 2*(a : ℚ)-1 ≠ 0 := by linarith
    interval_cases r <;> norm_num [pdaFactor] <;> push_cast
    all_goals
      generalize hodd : 2*(a : ℚ)-1 = q at odd ⊢
      field_simp [den, odd]
      subst q
      ring
  have all : ∀ m : ℕ, coeffKernel (r : ℤ) (m+1) =
      catalanWeight (m+1) * pdaFactor r ((m+1 : ℕ) : ℚ)
        (pdaCentralRatio (m+1)) := by
    intro m
    induction m with
    | zero =>
      interval_cases r <;>
        norm_num [coeffKernel, catalanWeight, pdaFactor, pdaCentralRatio]
    | succ m ih =>
      simpa only [Nat.succ_eq_add_one] using step (m+1) (by omega) ih
  simpa only [show n-1+1=n by omega] using all (n-1)

/-- Closed form of the already known PDA mean; useful for the variance. -/
def pdaMeanClosed (n : ℕ) : ℚ :=
  ((n : ℚ)-1) * (-3*pdaCentralRatio n+4*(n : ℚ)-2) / (6*(n : ℚ))

/-- Explicit PDA variance, using only n and one central-binomial ratio. -/
def pdaVarianceClosed (n : ℕ) : ℚ :=
  -((n : ℚ)-1)^2 * (pdaCentralRatio n)^2 / (4*(n : ℚ)^2) +
  pdaCentralRatio n *
    (-11*(n : ℚ)/24 - 47/48 + 5/(6*(n : ℚ)) +
      35/(48*(n : ℚ)^2) - 1/(8*(n : ℚ)^3)) +
  8*(n : ℚ)^2/45 + 244*(n : ℚ)/105 - 754/315 -
    1/(15*(n : ℚ)) - 26/(63*(n : ℚ)^2) + 13/(35*(n : ℚ)^3)

theorem pda_mean_closed (n : ℕ) (hn : 1 ≤ n) : pdaMean n=pdaMeanClosed n := by
  have h0 := pda_kernel_zero n hn
  have hm := pda_kernel_minus_one n
  have h1 := pda_kernel_factor 1 n (by omega) (by omega) hn
  have h2 := pda_kernel_factor 2 n (by omega) (by omega) hn
  have h3 := pda_kernel_factor 3 n (by omega) (by omega) hn
  have h4 := pda_kernel_factor 4 n (by omega) (by omega) hn
  have h5 := pda_kernel_factor 5 n (by omega) (by omega) hn
  have hc : catalanWeight n ≠ 0 := ne_of_gt (pda_catalan_pos n hn)
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  unfold pdaMean pdaMeanNumerator series01 series20 pdaMeanClosed
  norm_num at h1 h2 h3 h4 h5
  rw [h0, hm, h1, h2, h3, h4, h5]
  norm_num [pdaFactor] <;> field_simp [hc, hnQ] <;> ring

theorem pda_variance_closed (n : ℕ) (hn : 1 ≤ n) :
    pdaVariance n=pdaVarianceClosed n := by
  have h0 := pda_kernel_zero n hn
  have hm := pda_kernel_minus_one n
  have h1 := pda_kernel_factor 1 n (by omega) (by omega) hn
  have h2 := pda_kernel_factor 2 n (by omega) (by omega) hn
  have h3 := pda_kernel_factor 3 n (by omega) (by omega) hn
  have h4 := pda_kernel_factor 4 n (by omega) (by omega) hn
  have h5 := pda_kernel_factor 5 n (by omega) (by omega) hn
  have h6 := pda_kernel_factor 6 n (by omega) (by omega) hn
  have h7 := pda_kernel_factor 7 n (by omega) (by omega) hn
  have h8 := pda_kernel_factor 8 n (by omega) (by omega) hn
  have h9 := pda_kernel_factor 9 n (by omega) (by omega) hn
  have h10 := pda_kernel_factor 10 n (by omega) (by omega) hn
  have h11 := pda_kernel_factor 11 n (by omega) (by omega) hn
  have hc : catalanWeight n ≠ 0 := ne_of_gt (pda_catalan_pos n hn)
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  unfold pdaVariance
  rw [pda_mean_closed n hn]
  unfold pdaSecond pdaSecondNumerator series02 series21 series40
  norm_num at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  rw [h0, hm, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  norm_num [pdaFactor, pdaMeanClosed, pdaVarianceClosed] <;>
    field_simp [hc, hnQ] <;> ring

end LeafVariance
