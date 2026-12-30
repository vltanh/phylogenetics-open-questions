import IndelSpectra.Binomial

/-!
All-size lower bounds for the literal fair-binomial point probabilities.
The central mass is obtained from its exact recurrence, without a CLT or
an assumed concentration estimate. Off-centre masses are handled by exact
successive ratios.
-/

namespace IndelSpectra
noncomputable section
open scoped BigOperators

theorem fairBinomial_even_recurrence (m : ℕ) :
    (2 * (m : ℝ) + 2) * fairBinomial (2 * (m + 1)) (m + 1) =
      (2 * (m : ℝ) + 1) * fairBinomial (2 * m) m := by
  have hn : (m + 1) * (2 * (m + 1)).choose (m + 1) =
      2 * (2 * m + 1) * (2 * m).choose m := by
    simpa only [Nat.centralBinom] using Nat.succ_mul_centralBinom_succ m
  have hr : ((m : ℝ) + 1) * ((2 * (m + 1)).choose (m + 1) : ℝ) =
      2 * (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) := by
    exact_mod_cast hn
  have hp : (2 : ℝ) ^ (2 * (m + 1)) = 4 * (2 : ℝ) ^ (2 * m) := by
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
    ring
  unfold fairBinomial
  rw [hp]
  calc
    (2 * (m : ℝ) + 2) * (((2 * (m + 1)).choose (m + 1) : ℝ) /
        (4 * (2 : ℝ) ^ (2 * m))) =
        (((m : ℝ) + 1) * ((2 * (m + 1)).choose (m + 1) : ℝ)) /
          (2 * (2 : ℝ) ^ (2 * m)) := by
      field_simp <;> ring
    _ = (2 * (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ)) /
        (2 * (2 : ℝ) ^ (2 * m)) := by rw [hr]
    _ = (2 * (m : ℝ) + 1) * (((2 * m).choose m : ℝ) / (2 : ℝ) ^ (2 * m)) := by
      field_simp <;> ring

/-- Polynomial invariant for the central recurrence. -/
theorem central_square_step (m p q : ℝ) (hm : 0 ≤ m)
    (hrec : (2*m+2)*q = (2*m+1)*p)
    (hbound : 1 ≤ (4*m+1)*p^2) : 1 ≤ (4*m+5)*q^2 := by
  have hd : 0 < (2*m+2)^2 := sq_pos_of_pos (by linarith)
  have hid : (2*m+2)^2 * ((4*m+5)*q^2) =
      ((2*m+2)^2*(4*m+1)+1)*p^2 := by
    calc
      _ = (4*m+5)*((2*m+2)*q)^2 := by ring
      _ = (4*m+5)*((2*m+1)*p)^2 := by rw [hrec]
      _ = _ := by ring
  apply le_of_mul_le_mul_left _ hd
  calc
    (2*m+2)^2 * 1 ≤ (2*m+2)^2 * ((4*m+1)*p^2) :=
      mul_le_mul_of_nonneg_left hbound hd.le
    _ ≤ ((2*m+2)^2*(4*m+1)+1)*p^2 := by nlinarith [sq_nonneg p]
    _ = (2*m+2)^2 * ((4*m+5)*q^2) := hid.symm

theorem fairBinomial_even_square (m : ℕ) :
    1 ≤ (4 * (m : ℝ) + 1) * (fairBinomial (2*m) m)^2 := by
  induction m with
  | zero => norm_num [fairBinomial]
  | succ m ih =>
      have h := central_square_step (m : ℝ)
        (fairBinomial (2*m) m) (fairBinomial (2*(m+1)) (m+1))
        (Nat.cast_nonneg m) (fairBinomial_even_recurrence m) ih
      convert h using 1 <;> push_cast <;> ring

theorem fairBinomial_odd_even (m : ℕ) :
    fairBinomial (2*m+1) m = fairBinomial (2*(m+1)) (m+1) := by
  have hsym : (2*m+1).choose (m+1) = (2*m+1).choose m := by
    have h := Nat.choose_symm (show m+1 ≤ 2*m+1 by omega)
    simpa only [show 2*m+1-(m+1) = m by omega] using h.symm
  have hc : (2*(m+1)).choose (m+1) = 2 * (2*m+1).choose m := by
    rw [show 2*(m+1) = (2*m+1)+1 by omega, Nat.choose_succ_succ, hsym]
    omega
  unfold fairBinomial
  rw [hc, show 2*(m+1) = (2*m+1)+1 by omega, pow_succ]
  push_cast
  field_simp <;> ring

/-- A uniform square lower bound at the actual mode, including both parities. -/
theorem fairBinomial_mode_square (n : ℕ) :
    1 ≤ 4 * ((n : ℝ)+1) * (fairBinomial n (n/2))^2 := by
  have hparity : n = 2*(n/2) ∨ n = 2*(n/2)+1 := by omega
  rcases hparity with hn | hn
  · have h := fairBinomial_even_square (n/2)
    rw [← hn] at h
    have hn' : (n : ℝ) = 2 * ((n/2 : ℕ) : ℝ) := by exact_mod_cast hn
    have hm : 0 ≤ ((n/2 : ℕ) : ℝ) := Nat.cast_nonneg _
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  · have h := fairBinomial_even_square (n/2+1)
    rw [← fairBinomial_odd_even, ← hn] at h
    have hn' : (n : ℝ) = 2 * ((n/2 : ℕ) : ℝ) + 1 := by exact_mod_cast hn
    push_cast at h
    have hm : 0 ≤ ((n/2 : ℕ) : ℝ) := Nat.cast_nonneg _
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

theorem fairBinomial_mode_lower (n : ℕ) :
    1 / (2 * Real.sqrt ((n : ℝ)+1)) ≤ fairBinomial n (n/2) := by
  have hn : 0 < (n : ℝ)+1 := by positivity
  have hs : 0 < Real.sqrt ((n : ℝ)+1) := Real.sqrt_pos.2 hn
  have hsq := Real.sq_sqrt hn.le
  have hp := fairBinomial_nonneg n (n/2)
  have hb := fairBinomial_mode_square n
  have hmul : 1 ≤ 2 * Real.sqrt ((n : ℝ)+1) * fairBinomial n (n/2) := by
    have hnon : 0 ≤ 2 * Real.sqrt ((n : ℝ)+1) * fairBinomial n (n/2) := by positivity
    have heq : (2 * Real.sqrt ((n : ℝ)+1) * fairBinomial n (n/2))^2 =
        4 * ((n : ℝ)+1) * (fairBinomial n (n/2))^2 := by
      calc
        _ = 4 * (Real.sqrt ((n : ℝ)+1))^2 * (fairBinomial n (n/2))^2 := by ring
        _ = _ := by rw [hsq]
    apply (sq_le_sq₀ (by norm_num) hnon).mp
    simpa only [one_pow, heq] using hb
  apply (div_le_iff₀ (by positivity : 0 < 2 * Real.sqrt ((n : ℝ)+1))).2
  nlinarith

theorem central_ratio_factor (N M J : ℝ) (hN : 0 < N) (hM : 0 ≤ M) (hJ : 0 ≤ J)
    (hlo : 2*M ≤ N) (hhi : N ≤ 2*M+2) :
    (1-4*(J+1)/N)*(M+J+1) ≤ N-M-J := by
  have hpoly : N*(2*M+2*J+1-N) ≤ 4*(J+1)*(M+J+1) := by
    calc
      _ ≤ N*(2*J+2) := mul_le_mul_of_nonneg_left (by linarith) hN.le
      _ ≤ (2*M+2)*(2*J+2) := mul_le_mul_of_nonneg_right hhi (by linarith)
      _ ≤ _ := by nlinarith [sq_nonneg J]
  have hdiv : (4*(J+1)/N)*N = 4*(J+1) := div_mul_cancel₀ _ hN.ne'
  have hid := congrArg (fun x : ℝ => x*(M+J+1)) hdiv
  apply le_of_mul_le_mul_right _ hN
  nlinarith

/-- One exact upward step from the mode, with a numerical relative lower bound. -/
theorem fairBinomial_upper_step (n j : ℕ) (hn : 0 < n) (hj : 8*(j+1) ≤ n) :
    (1-4*((j : ℝ)+1)/(n : ℝ))*fairBinomial n (n/2+j) ≤
      fairBinomial n (n/2+(j+1)) := by
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hk : n/2+j ≤ n := by omega
  have hden : 0 < ((n/2+j+1 : ℕ) : ℝ) := by positivity
  have hcoeff : (1-4*((j : ℝ)+1)/(n : ℝ))*((n/2+j+1 : ℕ) : ℝ) ≤
      ((n-(n/2+j) : ℕ) : ℝ) := by
    have hlo : (2 * (n / 2 : ℕ) : ℕ) ≤ n := by omega
    have hhi : n ≤ 2 * (n / 2) + 2 := by omega
    have hloReal := (Nat.cast_le (α := ℝ)).2 hlo
    have hhiReal := (Nat.cast_le (α := ℝ)).2 hhi
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hloReal hhiReal
    simp only [Nat.cast_sub hk, Nat.cast_add, Nat.cast_one, sub_add_eq_sub_sub]
    exact central_ratio_factor (n : ℝ) ((n/2 : ℕ) : ℝ) (j : ℝ)
      hnr (Nat.cast_nonneg _) (Nat.cast_nonneg _) hloReal hhiReal
  have hrec := fairBinomial_ratio n (n/2+j)
  apply le_of_mul_le_mul_right _ hden
  calc
    ((1-4*((j : ℝ)+1)/(n : ℝ))*fairBinomial n (n/2+j)) *
        ((n/2+j+1 : ℕ) : ℝ) =
        ((1-4*((j : ℝ)+1)/(n : ℝ))*((n/2+j+1 : ℕ) : ℝ)) *
          fairBinomial n (n/2+j) := by ring
    _ ≤ ((n-(n/2+j) : ℕ) : ℝ)*fairBinomial n (n/2+j) :=
      mul_le_mul_of_nonneg_right hcoeff (fairBinomial_nonneg _ _)
    _ = fairBinomial n (n/2+(j+1))*((n/2+j+1 : ℕ) : ℝ) := by
      simpa only [Nat.add_assoc, mul_comm] using hrec.symm

theorem fairBinomial_upper_product (n s : ℕ) (hn : 0 < n) (hs : 8*s ≤ n) :
    fairBinomial n (n/2) *
      (∏ j ∈ Finset.range s, (1-4*((j : ℝ)+1)/(n : ℝ))) ≤
        fairBinomial n (n/2+s) := by
  revert hs
  induction s with
  | zero => intro hs; simp
  | succ s ih =>
      intro hs
      have hprev : 8*s ≤ n := by omega
      have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
      have hsreal : 8*((s : ℝ)+1) ≤ (n : ℝ) := by exact_mod_cast hs
      have hhalf : 4*((s : ℝ)+1)/(n : ℝ) ≤ 1/2 :=
        (div_le_iff₀ hnr).mpr (by linarith)
      have hfac : 0 ≤ 1-4*((s : ℝ)+1)/(n : ℝ) := by linarith
      rw [Finset.prod_range_succ]
      calc
        _ = (1-4*((s : ℝ)+1)/(n : ℝ)) *
            (fairBinomial n (n/2) *
              ∏ j ∈ Finset.range s, (1-4*((j : ℝ)+1)/(n : ℝ))) := by ring
        _ ≤ (1-4*((s : ℝ)+1)/(n : ℝ))*fairBinomial n (n/2+s) :=
          mul_le_mul_of_nonneg_left (ih hprev) hfac
        _ ≤ fairBinomial n (n/2+(s+1)) := fairBinomial_upper_step n s hn hs

theorem sum_range_cast_add_one (s : ℕ) :
    (∑ j ∈ Finset.range s, ((j : ℝ)+1)) = (s : ℝ)*((s : ℝ)+1)/2 := by
  induction s with
  | zero => simp
  | succ s ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

theorem central_ratio_product_lower (n s : ℕ) (hn : 0 < n) (hs : 8*s ≤ n) :
    Real.exp (-4*(s : ℝ)*((s : ℝ)+1)/(n : ℝ)) ≤
      ∏ j ∈ Finset.range s, (1-4*((j : ℝ)+1)/(n : ℝ)) := by
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hx0 : ∀ j ∈ Finset.range s, 0 ≤ 4*((j : ℝ)+1)/(n : ℝ) := by
    intro j hj
    positivity
  have hxhalf : ∀ j ∈ Finset.range s, 4*((j : ℝ)+1)/(n : ℝ) ≤ 1/2 := by
    intro j hj
    have hjn : 8*(j+1) ≤ n := by have := Finset.mem_range.mp hj; omega
    have hjr : 8*((j : ℝ)+1) ≤ (n : ℝ) := by exact_mod_cast hjn
    exact (div_le_iff₀ hnr).mpr (by linarith)
  have hsum : (∑ j ∈ Finset.range s, 4*((j : ℝ)+1)/(n : ℝ)) =
      2*(s : ℝ)*((s : ℝ)+1)/(n : ℝ) := by
    rw [← Finset.sum_div, ← Finset.mul_sum, sum_range_cast_add_one]
    ring
  have h := product_one_sub_lower (Finset.range s)
    (fun j => 4*((j : ℝ)+1)/(n : ℝ)) hx0 hxhalf
  rw [hsum] at h
  convert h using 1 <;> congr 1 <;> ring

/-- Complete all-size local bound on the upper side of the mode. -/
theorem fairBinomial_upper_lower (n s : ℕ) (hn : 0 < n) (hs : 8*s ≤ n) :
    Real.exp (-4*(s : ℝ)*((s : ℝ)+1)/(n : ℝ)) /
      (2*Real.sqrt ((n : ℝ)+1)) ≤ fairBinomial n (n/2+s) := by
  calc
    _ = (1/(2*Real.sqrt ((n : ℝ)+1))) *
        Real.exp (-4*(s : ℝ)*((s : ℝ)+1)/(n : ℝ)) := by ring
    _ ≤ fairBinomial n (n/2) *
        (∏ j ∈ Finset.range s, (1-4*((j : ℝ)+1)/(n : ℝ))) :=
      mul_le_mul (fairBinomial_mode_lower n) (central_ratio_product_lower n s hn hs)
        (Real.exp_pos _).le (fairBinomial_nonneg _ _)
    _ ≤ _ := fairBinomial_upper_product n s hn hs

theorem fairBinomial_reflect (n r : ℕ) (hr : r ≤ n) :
    fairBinomial n (n-r) = fairBinomial n r := by
  unfold fairBinomial
  rw [Nat.choose_symm hr]

/-- Complete all-size bound at every central integer, using a computed radius.
The hypotheses are only trial/radius arithmetic; no probability bound is assumed. -/
theorem fairBinomial_local_lower (n r : ℕ) (hn : 0 < n) (hr : r ≤ n)
    (hrad : 8*(max r (n-r)-n/2) ≤ n) :
    Real.exp (-4*((max r (n-r)-n/2 : ℕ) : ℝ)*
        (((max r (n-r)-n/2 : ℕ) : ℝ)+1)/(n : ℝ)) /
      (2*Real.sqrt ((n : ℝ)+1)) ≤ fairBinomial n r := by
  have hmiddle : n/2 ≤ max r (n-r) := by omega
  have hindex : n/2+(max r (n-r)-n/2) = max r (n-r) := by omega
  have hp : fairBinomial n (max r (n-r)) = fairBinomial n r := by
    rcases le_total r (n-r) with h | h
    · rw [max_eq_right h, fairBinomial_reflect n r hr]
    · rw [max_eq_left h]
  have h := fairBinomial_upper_lower n (max r (n-r)-n/2) hn hrad
  rwa [hindex, hp] at h

theorem binomialLower_pos (M : ℕ) (A : ℝ) : 0 < binomialLower M A := by
  unfold binomialLower
  positivity

/-- A common central bound obtained entirely from trial and radius arithmetic. -/
theorem fairBinomial_uniform_lower (n r M : ℕ) (A : ℝ)
    (hn : 0 < n) (hr : r ≤ n) (hrad : 8*binomialRadius n r ≤ n)
    (hM : n ≤ M) (hA : binomialPenalty n r ≤ A) :
    binomialLower M A ≤ fairBinomial n r := by
  have hexp : Real.exp (-A) ≤ Real.exp (-binomialPenalty n r) :=
    Real.exp_le_exp.mpr (by linarith)
  have hden : 2*Real.sqrt ((n : ℝ)+1) ≤ 2*Real.sqrt ((M : ℝ)+1) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.sqrt_le_sqrt
    exact_mod_cast Nat.add_le_add_right hM 1
  have hlocal : Real.exp (-binomialPenalty n r)/(2*Real.sqrt ((n : ℝ)+1)) ≤
      fairBinomial n r := by
    simpa only [binomialPenalty, binomialRadius, neg_div, neg_mul] using
      fairBinomial_local_lower n r hn hr hrad
  exact (div_le_div₀ (Real.exp_pos _).le hexp (by positivity) hden).trans hlocal

theorem binomialRadius_le (n r : ℕ) (hr : r ≤ n) :
    (binomialRadius n r : ℝ) ≤ |(r : ℝ)-(n : ℝ)/2|+1 := by
  have hmid : n/2 ≤ max r (n-r) := by omega
  have hf : (n : ℝ) ≤ 2*((n/2 : ℕ) : ℝ)+1 := by
    exact_mod_cast (show n ≤ 2*(n/2)+1 by omega)
  have hm : ((max r (n-r) : ℕ) : ℝ) ≤ (n : ℝ)/2 + |(r : ℝ)-(n : ℝ)/2| := by
    rcases le_total r (n-r) with h | h
    · rw [max_eq_right h, Nat.cast_sub hr]
      linarith [neg_abs_le ((r : ℝ)-(n : ℝ)/2)]
    · rw [max_eq_left h]
      linarith [le_abs_self ((r : ℝ)-(n : ℝ)/2)]
  unfold binomialRadius
  rw [Nat.cast_sub hmid]
  linarith

/-- The complete square-root-window bound, with explicit universal constants. -/
theorem fairBinomial_sqrt_lower (n r : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hsize : 64*(C+1)^2 ≤ (n : ℝ))
    (hcenter : |(r : ℝ)-(n : ℝ)/2| ≤ C*Real.sqrt (n : ℝ)) :
    Real.exp (-16*(C+1)^2)/(2*Real.sqrt ((n : ℝ)+1)) ≤ fairBinomial n r := by
  have hnr : 0 < (n : ℝ) := by nlinarith [sq_nonneg C]
  have hn : 0 < n := by exact_mod_cast hnr
  have hs0 : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  have hs2 : (Real.sqrt (n : ℝ))^2 = (n : ℝ) := Real.sq_sqrt hnr.le
  have hsmall : 8*(C+1) ≤ Real.sqrt (n : ℝ) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hs1 : 1 ≤ Real.sqrt (n : ℝ) := by linarith
  have hwindow : 8*(C*Real.sqrt (n : ℝ)+1) ≤ (n : ℝ) := by
    have hm := mul_le_mul_of_nonneg_right hsmall hs0
    nlinarith
  have hrReal : (r : ℝ) ≤ (n : ℝ) := by
    have hu := (abs_le.mp hcenter).2
    linarith
  have hr : r ≤ n := (Nat.cast_le (α := ℝ)).1 hrReal
  have hd : (binomialRadius n r : ℝ) ≤ C*Real.sqrt (n : ℝ)+1 :=
    (binomialRadius_le n r hr).trans (by linarith)
  have hrad : 8*binomialRadius n r ≤ n := by
    have h : 8*(binomialRadius n r : ℝ) ≤ (n : ℝ) := by linarith
    apply (Nat.cast_le (α := ℝ)).1
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
  have hd0 : 0 ≤ (binomialRadius n r : ℝ) := Nat.cast_nonneg _
  have hdu : (binomialRadius n r : ℝ) ≤ (C+1)*Real.sqrt (n : ℝ) := by nlinarith
  have hdv : (binomialRadius n r : ℝ)+1 ≤ (C+2)*Real.sqrt (n : ℝ) := by nlinarith
  have hprod := mul_le_mul hdu hdv (by linarith : 0 ≤ (binomialRadius n r : ℝ)+1)
    (mul_nonneg (by linarith : 0 ≤ C+1) hs0)
  have hcoef : 4*(C+1)*(C+2) ≤ 16*(C+1)^2 := by nlinarith [sq_nonneg C]
  have hpen : binomialPenalty n r ≤ 16*(C+1)^2 := by
    unfold binomialPenalty
    apply (div_le_iff₀ hnr).mpr
    calc
      4*(binomialRadius n r : ℝ)*((binomialRadius n r : ℝ)+1) ≤
          4*((C+1)*Real.sqrt (n : ℝ)*((C+2)*Real.sqrt (n : ℝ))) := by nlinarith
      _ = 4*(C+1)*(C+2)*(n : ℝ) := by
        calc
          _ = 4*(C+1)*(C+2)*(Real.sqrt (n : ℝ))^2 := by ring
          _ = _ := by rw [hs2]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hnr.le
  simpa only [binomialLower, neg_mul] using
    fairBinomial_uniform_lower n r n (16*(C+1)^2) hn hr hrad le_rfl hpen

/-- The manuscript's central-binomial estimate, now proved for every admissible size. -/
theorem fairBinomial_paper_lower (n r : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hsize : 64*(C+1)^2 ≤ (n : ℝ))
    (hcenter : |(r : ℝ)-(n : ℝ)/2| ≤ C*Real.sqrt (n : ℝ)) :
    Real.exp (-16*(C+1)^2)/(6*Real.sqrt (n : ℝ)) ≤ fairBinomial n r := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by nlinarith [sq_nonneg C]
  have hs0 := Real.sqrt_nonneg (n : ℝ)
  have hs2 := Real.sq_sqrt (show 0 ≤ (n : ℝ) by positivity)
  have hs : Real.sqrt ((n : ℝ)+1) ≤ 3*Real.sqrt (n : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith
  have hden : 2*Real.sqrt ((n : ℝ)+1) ≤ 6*Real.sqrt (n : ℝ) := by linarith
  exact (div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hden).trans
    (fairBinomial_sqrt_lower n r C hC hsize hcenter)

end
end IndelSpectra
