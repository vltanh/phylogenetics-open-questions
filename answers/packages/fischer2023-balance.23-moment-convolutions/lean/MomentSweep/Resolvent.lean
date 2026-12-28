module

public import MomentSweep.Defs
import all MomentSweep.Defs

public section
namespace MomentSweep

open PowerSeries

private theorem cat_eq_catalan (n : ℕ) : cat n = catalan n := by
  rw [catalan_eq_centralBinom_div]
  rfl

private theorem central_mul_cat (n : ℕ) : central n = (n+1) * cat n := by
  rw [cat_eq_catalan, succ_mul_catalan_eq_centralBinom]
  rfl

private theorem central_step (n : ℕ) :
    central (n+1) = 2 * ∑ i ∈ Finset.range (n+1), cat i * central (n-i) := by
  let a (i : ℕ) := cat i * central (n-i)
  have flip : (∑ i ∈ Finset.range (n+1), a i) =
      ∑ i ∈ Finset.range (n+1), cat (n-i) * central i := by
    rw [← Finset.sum_range_reflect a (n+1)]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have h₁ : n+1-1-i = n-i := by omega
    have h₂ : n-(n-i) = i := by omega
    simp only [a, h₁, h₂]
  calc
    _ = (n+2) * ∑ i ∈ Finset.range (n+1), cat i * cat (n-i) := by
      rw [central_mul_cat, cat_eq_catalan, catalan_succ',
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => catalan i * catalan j)]
      simp only [cat_eq_catalan]
    _ = ∑ i ∈ Finset.range (n+1), (cat i * central (n-i) + cat (n-i) * central i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have h : n+2 = (n-i+1) + (i+1) := by omega
      rw [h, central_mul_cat (n-i), central_mul_cat i]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, two_mul]
      exact congrArg (fun t => (∑ i ∈ Finset.range (n+1), a i) + t) flip.symm

private theorem coefficient_product (F G : PowerSeries ℕ) (n : ℕ) :
    coeff n (F * G) = ∑ i ∈ Finset.range (n+1), coeff i F * coeff (n-i) G := by
  rw [coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i F * coeff j G) n

private theorem central_series :
    mk central = (1 : PowerSeries ℕ) + X * (C 2 * (mk cat * mk central)) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [central, coeff_zero_X_mul, coeff_one]
  | succ n =>
    simp only [coeff_mk, map_add, coeff_one, Nat.succ_ne_zero, if_false, zero_add,
      coeff_succ_X_mul, coeff_C_mul, coefficient_product]
    exact central_step n

private theorem resolve_coefficient (S : ℕ → ℕ) (n : ℕ) :
    coeff n (X * (mk central * mk S)) = resolve S n := by
  cases n with
  | zero => simp [resolve, coeff_zero_X_mul]
  | succ n =>
    simp only [coeff_succ_X_mul, coefficient_product, coeff_mk, resolve, Nat.add_sub_cancel]
    rw [← Finset.sum_range_reflect (fun i => central i * S (n-i)) (n+1)]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have h₁ : n+1-1-i = n-i := by omega
    have h₂ : n-(n-i) = i := by omega
    rw [h₁, h₂]

theorem resolve_step (S : ℕ → ℕ) (n : ℕ) :
    resolve S (n+1) = S n + 2 * ∑ i ∈ Finset.range (n+1), cat i * resolve S (n-i) := by
  let Y : PowerSeries ℕ := X * (mk central * mk S)
  have identity : Y = X * mk S + X * (C 2 * (mk cat * Y)) := by
    unfold Y
    conv_lhs => rw [central_series]
    rw [add_mul, mul_add, one_mul]
    congr 1
    ac_rfl
  have coeff_Y (j : ℕ) : coeff j Y = resolve S j := resolve_coefficient S j
  have product : coeff n (mk cat * Y) =
      ∑ i ∈ Finset.range (n+1), cat i * resolve S (n-i) := by
    rw [coefficient_product]
    simp only [coeff_mk, coeff_Y]
  have h := congrArg (coeff (n+1)) identity
  simpa only [coeff_Y, map_add, coeff_succ_X_mul, coeff_mk, coeff_C_mul, product] using h

theorem resolve_unique (A S : ℕ → ℕ) (h0 : A 0 = 0)
    (hstep : ∀ n, A (n+1) = S n + 2 * ∑ i ∈ Finset.range (n+1), cat i * A (n-i)) (n : ℕ) :
    A n = resolve S n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa [resolve]
    | succ n =>
      rw [hstep, resolve_step]
      congr 2
      apply Finset.sum_congr rfl
      intro i _
      rw [ih (n-i) (by omega)]

end MomentSweep
