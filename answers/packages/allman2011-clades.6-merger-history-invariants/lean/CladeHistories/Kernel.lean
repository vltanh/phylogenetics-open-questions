import CladeHistories.Defs

namespace CladeHistories
open scoped BigOperators
open Finset Polynomial

 theorem rate_strictMono : StrictMono rate := by
  apply strictMono_nat_of_lt_succ
  intro n
  simp only [rate]
  omega

 theorem rate_choose (n : ℕ) : rate n = (n + 1).choose 2 := by
  induction n with
  | zero => simp [rate]
  | succ n ih =>
    rw [rate, ih]
    have h := Nat.choose_succ_succ (n + 1) 1
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h.symm

 theorem countCoefficient_diagonal_ne_zero (k j : ℕ) (hj : j ≤ k) :
    countCoefficient k j j ≠ 0 := by
  apply div_ne_zero
  · apply Finset.prod_ne_zero_iff.mpr
    intro r hr
    have hpos : 0 < rate r := by
      have h := rate_strictMono (show 0 < r by have := (Finset.mem_Ioc.mp hr).1; omega)
      simpa [rate] using h
    exact_mod_cast (Nat.ne_of_gt hpos)
  · apply Finset.prod_ne_zero_iff.mpr
    intro r hr
    have hne : r ≠ j := (Finset.mem_erase.mp hr).1
    apply sub_ne_zero.mpr
    exact_mod_cast (rate_strictMono.injective.ne hne)

 theorem countPolynomial_coefficient (k j i : ℕ) (hi : i ≤ k) :
    (countPolynomial k j).coeff (rate i) =
      if j ≤ i then countCoefficient k j i else 0 := by
  classical
  rw [countPolynomial, Polynomial.finsetSum_coeff]
  by_cases hji : j ≤ i
  · rw [if_pos hji]
    calc
      _ = (Polynomial.monomial (rate i) (countCoefficient k j i)).coeff (rate i) := by
        apply Finset.sum_eq_single i
        · intro r hr hri
          simp [Polynomial.coeff_monomial_apply, rate_strictMono.injective.ne hri]
        · intro hn
          exact False.elim (hn (Finset.mem_Icc.mpr ⟨hji, hi⟩))
      _ = _ := Polynomial.coeff_monomial_same _ _
  · rw [if_neg hji]
    apply Finset.sum_eq_zero
    intro r hr
    have hri : r ≠ i := by have := (Finset.mem_Icc.mp hr).1; omega
    simp [Polynomial.coeff_monomial_apply, rate_strictMono.injective.ne hri]

/-- The concrete Kingman count polynomials are independent; incoming count is fixed. -/
 theorem count_polynomials_independent (k : ℕ) (a : Fin (k + 1) → ℚ)
    (hz : ∑ j : Fin (k + 1), Polynomial.C (a j) * countPolynomial k j.val = 0) :
    ∀ j, a j = 0 := by
  classical
  have aux : ∀ m : ℕ, ∀ j : Fin (k + 1), j.val < m → a j = 0 := by
    intro m
    induction m with
    | zero => intro j hj; omega
    | succ m ih =>
      intro j hj
      by_cases hjm : j.val < m
      · exact ih j hjm
      have heq : j.val = m := by omega
      have hc := congrArg (fun p : Polynomial ℚ => p.coeff (rate j.val)) hz
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
        Polynomial.coeff_zero] at hc
      have hs : (∑ i : Fin (k + 1), a i * (countPolynomial k i.val).coeff (rate j.val)) =
          a j * countCoefficient k j.val j.val := by
        calc
          _ = a j * (countPolynomial k j.val).coeff (rate j.val) := by
            apply Finset.sum_eq_single j
            · intro i hi hij
              have hvals : i.val ≠ j.val := fun h => hij (Fin.ext h)
              rcases lt_or_gt_of_ne hvals with hil | hil
              · rw [ih i (by omega), zero_mul]
              · rw [countPolynomial_coefficient k i.val j.val (by omega), if_neg (by omega), mul_zero]
            · simp
          _ = _ := by rw [countPolynomial_coefficient k j.val j.val (by omega), if_pos le_rfl]
      rw [hs] at hc
      exact (mul_eq_zero.mp hc).resolve_right (countCoefficient_diagonal_ne_zero k j.val (by omega))
  intro j
  exact aux (k + 1) j j.isLt

 theorem count_kernel_separates (k : ℕ) (a : Fin (k + 1) → ℚ)
    (h : ∀ x : ℚ, ∑ j : Fin (k + 1), (countPolynomial k j.val).eval x * a j = 0) :
    ∀ j, a j = 0 := by
  apply count_polynomials_independent k a
  apply Polynomial.funext
  intro x
  simpa [Polynomial.eval_finsetSum, mul_comm] using h x

 theorem count_kernel_separates_open (k : ℕ) (a : Fin (k + 1) → ℚ)
    (h : ∀ x : ℚ, 0 < x → x < 1 →
      ∑ j : Fin (k + 1), (countPolynomial k j.val).eval x * a j = 0) :
    ∀ j, a j = 0 := by
  apply count_polynomials_independent k a
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply (Set.Ioo_infinite (show (0 : ℚ) < 1 by norm_num)).mono
  intro x hx
  simpa [Polynomial.IsRoot, Polynomial.eval_finsetSum, mul_comm] using h x hx.1 hx.2

/-- Adaptive elimination: isolate the first edge, then fix its count before recursing. -/
 theorem protocol_zero_iff (p : Protocol) :
    (∀ x : ℕ → ℚ, p.value x = 0) ↔ p.leavesZero := by
  induction p with
  | leaf a => simp [Protocol.value, Protocol.leavesZero]
  | branch k f ih =>
    constructor
    · intro h j
      apply (ih j).mp
      intro tail
      have hz : ∀ z : ℚ, ∑ i : Fin (k + 1),
          (countPolynomial k i.val).eval z * (f i).value tail = 0 := by
        intro z
        let x : ℕ → ℚ := fun n => match n with | 0 => z | r + 1 => tail r
        simpa [Protocol.value, x] using h x
      exact count_kernel_separates k (fun i => (f i).value tail) hz j
    · intro h x
      change ∑ j : Fin (k + 1),
        (countPolynomial k j.val).eval (x 0) * (f j).value (fun i => x (i + 1)) = 0
      apply Finset.sum_eq_zero
      intro j hj
      rw [(ih j).mpr (h j) _, mul_zero]

/-- Completeness already holds on the physical open survival-parameter cube. -/
 theorem protocol_open_zero_iff (p : Protocol) :
    (∀ x : ℕ → ℚ, (∀ i, 0 < x i ∧ x i < 1) → p.value x = 0) ↔ p.leavesZero := by
  induction p with
  | leaf a =>
    constructor
    · intro h
      exact h (fun _ => 1/2) (by intro i; constructor <;> norm_num)
    · intro h x hx
      exact h
  | branch k f ih =>
    constructor
    · intro h j
      apply (ih j).mp
      intro tail ht
      have hz : ∀ z : ℚ, 0 < z → z < 1 → ∑ i : Fin (k + 1),
          (countPolynomial k i.val).eval z * (f i).value tail = 0 := by
        intro z hz0 hz1
        let x : ℕ → ℚ := fun n => match n with | 0 => z | r + 1 => tail r
        have hx : ∀ i, 0 < x i ∧ x i < 1 := by
          intro i
          cases i with
          | zero => exact ⟨hz0, hz1⟩
          | succ r => exact ht r
        simpa [Protocol.value, x] using h x hx
      exact count_kernel_separates_open k (fun i => (f i).value tail) hz j
    · intro h x hx
      change ∑ j : Fin (k + 1),
        (countPolynomial k j.val).eval (x 0) * (f j).value (fun i => x (i + 1)) = 0
      apply Finset.sum_eq_zero
      intro j hj
      rw [(ih j).mpr (h j) _ (fun i => hx (i + 1)), mul_zero]

end CladeHistories
