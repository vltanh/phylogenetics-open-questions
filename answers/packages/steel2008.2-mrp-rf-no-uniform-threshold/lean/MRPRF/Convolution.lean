import MRPRF.Defs

/-! Arithmetic of the actual refinement-count composition sum.
No asymptotic estimate or moment bound is taken as a hypothesis. -/
namespace MRPRF

noncomputable section

open scoped BigOperators

theorem oddFact_pos (n : ℕ) : 0 < oddFact n := by
  induction n with
  | zero => norm_num [oddFact]
  | succ n ih =>
    rw [oddFact]
    exact mul_pos (by positivity) ih

theorem oddFact_nonneg (n : ℕ) : 0 ≤ oddFact n := (oddFact_pos n).le

/-- The two-part positive-composition sum, with total size m+2. -/
def convolution (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (m + 1), oddFact (i + 1) * oddFact (m + 1 - i)

theorem convolution_succ (m : ℕ) :
    convolution (m + 1) = oddFact (m + 2) +
      ((m : ℝ) + 3) * convolution m := by
  let t : ℕ → ℝ := fun i => oddFact (i + 1) * oddFact (m + 1 - i)
  let f : ℕ → ℝ := fun i => (2 * ((m + 1 - i : ℕ) : ℝ) + 1) * t i
  have hreflect :
      (∑ i ∈ Finset.range (m + 1), f i) =
      ∑ i ∈ Finset.range (m + 1), (2 * ((i + 1 : ℕ) : ℝ) + 1) * t i := by
    calc
      _ = ∑ i ∈ Finset.range (m + 1), f (m - i) := by
        symm
        simpa using Finset.sum_range_reflect f (m + 1)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        have hi' : i ≤ m := by simpa using hi
        have ha : m + 1 - (m - i) = i + 1 := by omega
        have hb : m - i + 1 = m + 1 - i := by omega
        simp only [f, t, ha, hb]
        ring
  have htwice :
      2 * (∑ i ∈ Finset.range (m + 1), f i) =
      2 * ((m : ℝ) + 3) * convolution m := by
    calc
      _ = (∑ i ∈ Finset.range (m + 1), f i) +
          ∑ i ∈ Finset.range (m + 1), f i := by ring
      _ = (∑ i ∈ Finset.range (m + 1), f i) +
          ∑ i ∈ Finset.range (m + 1),
            (2 * ((i + 1 : ℕ) : ℝ) + 1) * t i :=
        congrArg (fun z => (∑ i ∈ Finset.range (m + 1), f i) + z) hreflect
      _ = ∑ i ∈ Finset.range (m + 1),
          (f i + (2 * ((i + 1 : ℕ) : ℝ) + 1) * t i) := by
        rw [Finset.sum_add_distrib]
      _ = ∑ i ∈ Finset.range (m + 1), 2 * ((m : ℝ) + 3) * t i := by
        apply Finset.sum_congr rfl
        intro i hi
        have hi' : i ≤ m + 1 := by have := Finset.mem_range.mp hi; omega
        dsimp [f]
        rw [Nat.cast_sub hi']
        push_cast
        ring
      _ = _ := by
        rw [← Finset.mul_sum]
        rfl
  have hstep : convolution (m + 1) = oddFact (m + 2) +
      ∑ i ∈ Finset.range (m + 1), f i := by
    unfold convolution
    rw [Finset.sum_range_succ]
    have hlast : oddFact (m + 1 + 1) * oddFact (m + 1 + 1 - (m + 1)) =
        oddFact (m + 2) := by
      have he : m + 1 + 1 - (m + 1) = 1 := by omega
      rw [he]
      norm_num [oddFact]
    rw [hlast, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ m := by simpa using hi
    have he : m + 1 + 1 - i = (m + 1 - i) + 1 := by omega
    rw [he, show oddFact (m + 1 - i + 1) =
      (2 * ((m + 1 - i : ℕ) : ℝ) + 1) * oddFact (m + 1 - i) from rfl]
    dsimp [f, t]
    ring
  rw [hstep]
  linarith

/-- Uniform convolution bound, including the small exceptional induction bases. -/
theorem convolution_le (m : ℕ) : convolution m ≤ 3 * oddFact (m + 1) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hsmall : m ≤ 3
    · interval_cases m <;>
        norm_num [convolution, oddFact, Finset.sum_range_succ]
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have hk : 3 ≤ k := by omega
      have hkr : (3 : ℝ) ≤ k := by exact_mod_cast hk
      have hb := ih k (by omega)
      have hm := mul_le_mul_of_nonneg_left hb
        (by positivity : 0 ≤ (k : ℝ) + 3)
      have hp := mul_nonneg (sub_nonneg.mpr hkr) (oddFact_nonneg (k + 1))
      have hrec : oddFact (k + 2) = (2 * ((k : ℝ) + 1) + 1) * oddFact (k + 1) := by
        change (2 * ((k + 1 : ℕ) : ℝ) + 1) * oddFact (k + 1) = _
        simp only [Nat.cast_add, Nat.cast_one]
      rw [convolution_succ]
      change oddFact (k + 2) + ((k : ℝ) + 3) * convolution k ≤
        3 * oddFact (k + 2)
      nlinarith

theorem compCoeff_nonneg (r m : ℕ) : 0 ≤ compCoeff r m := by
  induction r generalizing m with
  | zero => exact oddFact_nonneg (m + 1)
  | succ r ih =>
    rw [compCoeff]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (oddFact_nonneg _) (ih _))

/-- Repeated convolution bounds every positive-composition coefficient. -/
theorem compCoeff_le (r m : ℕ) : compCoeff r m ≤ 3 ^ r * oddFact (m + 1) := by
  induction r generalizing m with
  | zero => simp [compCoeff]
  | succ r ih =>
    rw [compCoeff]
    calc
      _ ≤ ∑ i ∈ Finset.range (m + 1),
          oddFact (i + 1) * (3 ^ r * oddFact (m - i + 1)) := by
        exact Finset.sum_le_sum (fun i _ =>
          mul_le_mul_of_nonneg_left (ih _) (oddFact_nonneg _))
      _ = 3 ^ r * convolution m := by
        rw [convolution, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have he : m - i + 1 = m + 1 - i := by
          have := Finset.mem_range.mp hi
          omega
        rw [he]
        ring
      _ ≤ 3 ^ r * (3 * oddFact (m + 1)) :=
        mul_le_mul_of_nonneg_left (convolution_le m) (by positivity)
      _ = 3 ^ (r + 1) * oddFact (m + 1) := by rw [pow_succ]; ring

theorem oddFact_mul_factorial_le (a b : ℕ) :
    oddFact a * (b.factorial : ℝ) ≤ oddFact (a + b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hb := mul_le_mul_of_nonneg_left ih
      (by positivity : 0 ≤ (b : ℝ) + 1)
    have hp := mul_nonneg (by positivity : 0 ≤ 2 * (a : ℝ) + b)
      (oddFact_nonneg (a + b))
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      show a + (b + 1) = (a + b) + 1 by omega, oddFact]
    push_cast
    nlinarith

/-- One large denominator factor is retained; all other factors dominate a factorial. -/
theorem oddFact_ratio_le (M r : ℕ) (hr : 1 ≤ r) (hrM : r ≤ M) :
    oddFact (M - r) / oddFact M ≤
      1 / ((2 * (M : ℝ) - 1) * ((r - 1).factorial : ℝ)) := by
  have hM : 1 ≤ M := le_trans hr hrM
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hfactor : 0 < 2 * (M : ℝ) - 1 := by linarith
  have hfac : (0 : ℝ) < ((r - 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (r - 1)
  have hprod := oddFact_mul_factorial_le (M - r) (r - 1)
  rw [show M - r + (r - 1) = M - 1 by omega] at hprod
  have hrec : oddFact M = (2 * (M : ℝ) - 1) * oddFact (M - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
    rw [oddFact]
    push_cast
    ring
  apply (div_le_div_iff₀ (oddFact_pos M) (mul_pos hfactor hfac)).2
  have hb := mul_le_mul_of_nonneg_left hprod hfactor.le
  rw [hrec]
  nlinarith

theorem rfMoment_tail (m : ℕ) (q : ℝ) :
    rfMoment (m + 1) q - 1 =
    ∑ s ∈ Finset.range m,
      (q - 1) ^ (s + 1) * compCoeff (s + 1) (m - s - 1) / oddFact (m + 1) := by
  have hsplit : rfMoment (m + 1) q =
      ((∑ s ∈ Finset.range m,
        (q - 1) ^ (s + 1) * compCoeff (s + 1) (m - s - 1)) +
        oddFact (m + 1)) / oddFact (m + 1) := by
    unfold rfMoment
    rw [Finset.sum_range_succ']
    congr 1
    have hzero : (q - 1) ^ 0 * compCoeff 0 (m + 1 - 0 - 1) =
        oddFact (m + 1) := by simp [compCoeff]
    rw [hzero]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    rw [show m + 1 - (s + 1) - 1 = m - s - 1 by omega]
  rw [hsplit, add_div, div_self (ne_of_gt (oddFact_pos _)), add_sub_cancel_right]
  rw [Finset.sum_div]

/-- Finite-size bound on the complete RF moment; no moment hypothesis is assumed. -/
theorem rfMoment_sub_one_le (M : ℕ) (hM : 1 ≤ M) (q : ℝ) (hq : 1 ≤ q) :
    rfMoment M q - 1 ≤
      3 * (q - 1) * Real.exp (3 * (q - 1)) / (2 * (M : ℝ) - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  have hv : 0 ≤ q - 1 := sub_nonneg.mpr hq
  have hd : 0 < 2 * ((m + 1 : ℕ) : ℝ) - 1 := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hterm : ∀ s ∈ Finset.range m,
      (q - 1) ^ (s + 1) * compCoeff (s + 1) (m - s - 1) / oddFact (m + 1) ≤
      (3 * (q - 1) / (2 * ((m + 1 : ℕ) : ℝ) - 1)) *
        ((3 * (q - 1)) ^ s / (s.factorial : ℝ)) := by
    intro s hs
    have hsm : s < m := Finset.mem_range.mp hs
    have hc := compCoeff_le (s + 1) (m - s - 1)
    rw [show m - s - 1 + 1 = m - s by omega] at hc
    have hr := oddFact_ratio_le (m + 1) (s + 1) (by omega) (by omega)
    have hs' : m + 1 - (s + 1) = m - s := by omega
    simp only [hs', Nat.add_sub_cancel] at hr
    calc
      _ ≤ (q - 1) ^ (s + 1) * (3 ^ (s + 1) * oddFact (m - s)) /
          oddFact (m + 1) := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hc (pow_nonneg hv _)) (oddFact_nonneg _)
      _ = (3 * (q - 1)) ^ (s + 1) * (oddFact (m - s) / oddFact (m + 1)) := by
        rw [mul_pow]
        ring
      _ ≤ (3 * (q - 1)) ^ (s + 1) *
          (1 / ((2 * ((m + 1 : ℕ) : ℝ) - 1) * (s.factorial : ℝ))) :=
        mul_le_mul_of_nonneg_left hr (by positivity)
      _ = _ := by
        rw [pow_succ]
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
  rw [rfMoment_tail]
  calc
    _ ≤ ∑ s ∈ Finset.range m,
        (3 * (q - 1) / (2 * ((m + 1 : ℕ) : ℝ) - 1)) *
          ((3 * (q - 1)) ^ s / (s.factorial : ℝ)) := Finset.sum_le_sum hterm
    _ = (3 * (q - 1) / (2 * ((m + 1 : ℕ) : ℝ) - 1)) *
        ∑ s ∈ Finset.range m, (3 * (q - 1)) ^ s / (s.factorial : ℝ) := by
      rw [Finset.mul_sum]
    _ ≤ (3 * (q - 1) / (2 * ((m + 1 : ℕ) : ℝ) - 1)) *
        Real.exp (3 * (q - 1)) :=
      mul_le_mul_of_nonneg_left
        (Real.sum_le_exp_of_nonneg (mul_nonneg (by norm_num) hv) m)
        (div_nonneg (mul_nonneg (by norm_num) hv) hd.le)
    _ = _ := by ring

end

end MRPRF
