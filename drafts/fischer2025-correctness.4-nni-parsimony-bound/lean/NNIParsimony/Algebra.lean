import NNIParsimony.Defs

set_option autoImplicit false

namespace NNIParsimony
open Polynomial

@[simp] theorem fib_zero : fibPoly 0 = 0 := rfl
@[simp] theorem fib_one : fibPoly 1 = 1 := rfl
@[simp] theorem fib_two : fibPoly 2 = 1 := rfl
@[simp] theorem fib_path (n : ℕ) : fibPoly (n + 2) = pathPoly n := rfl

theorem fib_recur (n : ℕ) :
    fibPoly (n + 2) = fibPoly (n + 1) + 2 * X * fibPoly n := by
  cases n with
  | zero => simp [fibPoly, pathPoly]
  | succ n =>
    cases n with
    | zero => simp [fibPoly, pathPoly]
    | succ n => simp only [fibPoly, pathPoly]

theorem fib_add (a b : ℕ) :
    fibPoly (a + b + 1) =
      fibPoly (a + 1) * fibPoly (b + 1) + 2 * X * fibPoly a * fibPoly b := by
  induction b using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have h := fib_recur a
    simpa [Nat.add_assoc, pathPoly] using h
  | more b ih0 ih1 =>
    have ha := fib_recur (a + b + 1)
    have hb := fib_recur (b + 1)
    have hc := fib_recur b
    rw [show a + (b + 2) + 1 = (a + b + 1) + 2 by omega, ha]
    rw [show a + b + 1 + 1 = a + (b + 1) + 1 by omega, ih1, ih0]
    rw [show b + 2 + 1 = (b + 1) + 2 by omega, hb, hc]
    ring

theorem fib_singleton_add (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    fibPoly (a + b) = fibPoly a * fibPoly b +
      fibPoly a * (2 * X * fibPoly (b - 1)) +
      (2 * X * fibPoly (a - 1)) * fibPoly b := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
  have h := fib_add (a + 1) b
  have hr := fib_recur a
  rw [show a + 1 + (b + 1) = (a + 1) + b + 1 by omega]
  rw [h, hr]
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  ring

theorem fib_ambiguous_add (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    2 * X * fibPoly (a + b - 1) =
      2 * X * (fibPoly a * fibPoly b) +
      (2 * X * fibPoly (a - 1)) * (2 * X * fibPoly (b - 1)) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
  rw [show a + 1 + (b + 1) - 1 = a + b + 1 by omega, fib_add]
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  ring

theorem fib_as_path (n : ℕ) (hn : 0 < n) : fibPoly n = pathPoly (n - 2) := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => rfl
    | succ n => rfl

/-- Joining paths excludes exactly the independent sets containing both endpoints. -/
theorem path_join (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    pathPoly a * pathPoly b = pathPoly (a + b) +
      4 * X ^ 2 * pathPoly (a - 2) * pathPoly (b - 2) := by
  have h1 := fib_add (a + 1) (b + 1)
  have h2 := fib_add a b
  have h3 := fib_recur (a + b + 1)
  rw [show a + 1 + (b + 1) + 1 = (a + b + 1) + 2 by omega] at h1
  rw [h3, h2] at h1
  rw [show a + 1 + 1 = a + 2 by omega,
      show b + 1 + 1 = b + 2 by omega] at h1
  rw [fib_path, fib_path, fib_path] at h1
  rw [fib_as_path a ha, fib_as_path b hb] at h1
  linear_combination -h1

theorem forest_join (a b : ℕ) (ns : List ℕ) (ha : 0 < a) (hb : 0 < b) :
    forestPoly (a :: b :: ns) = forestPoly ((a + b) :: ns) +
      4 * X ^ 2 * forestPoly ((a - 2) :: (b - 2) :: ns) := by
  simp only [forestPoly]
  rw [← mul_assoc (pathPoly a), path_join a b ha hb]
  ring

theorem gap_add (p q : Poly) (j : ℕ) :
    coeffGap (p + q) j = coeffGap p j + coeffGap q j := by
  simp only [coeffGap, coeff_add]
  ring

theorem gap_shift_two (p : Poly) (j : ℕ) :
    coeffGap (4 * X ^ 2 * p) (j + 2) = 4 * coeffGap p j := by
  have h : 4 * X ^ 2 * p = (4 : Poly) * (X ^ 2 * p) := by ring
  rw [h]
  simp only [coeffGap, coeff_ofNat_mul]
  rw [show j + 2 + 1 = (j + 1) + 2 by omega, coeff_X_pow_mul,
      coeff_X_pow_mul]
  ring

theorem gap_shift_zero (p : Poly) : coeffGap (4 * X ^ 2 * p) 0 = 0 := by
  have h : 4 * X ^ 2 * p = (4 : Poly) * (X ^ 2 * p) := by ring
  rw [h]
  simp [coeffGap, coeff_X_pow_mul']

theorem gap_shift_one (p : Poly) : coeffGap (4 * X ^ 2 * p) 1 = 4 * p.coeff 0 := by
  have h : 4 * X ^ 2 * p = (4 : Poly) * (X ^ 2 * p) := by ring
  rw [h]
  simp [coeffGap, coeff_X_pow_mul']

end NNIParsimony
