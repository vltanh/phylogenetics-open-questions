module

public import ExactCycleTest.Bernstein
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

open scoped BigOperators
namespace ExactCycleTest

theorem restrict_nested (n k : ℕ) (b : ℕ → ℝ) (l r : ℝ) :
    restrict n b l r k =
      bernstein (n-k) (fun m => bernstein k (fun j => b (m+j)) r) l := by
  unfold restrict bernstein
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem restrict_affine (n k : ℕ) (b c : ℕ → ℝ) (u v l r : ℝ) :
    restrict n (fun i => u*b i+v*c i) l r k =
      u*restrict n b l r k + v*restrict n c l r k := by
  unfold restrict
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem restrict_left (n k : ℕ) (b : ℕ → ℝ) (l r : ℝ) (hk : k ≤ n) :
    restrict (n+1) b l r k = restrict n (controlsStep l b) l r k := by
  rw [restrict_nested, restrict_nested, show n+1-k = n-k+1 by omega, bernstein_succ]
  congr 1
  funext i
  simp only [controlsStep]
  rw [← bernstein_affine]
  simp only [Nat.add_right_comm i 1]

theorem restrict_right (n k : ℕ) (b : ℕ → ℝ) (l r : ℝ) :
    restrict (n+1) b l r (k+1) = restrict n (controlsStep r b) l r k := by
  rw [restrict_nested, restrict_nested, Nat.add_sub_add_right]
  congr 1
  funext i
  rw [bernstein_succ]
  rfl

theorem restrict_step (n k : ℕ) (b : ℕ → ℝ) (l r t : ℝ) (hk : k ≤ n) :
    controlsStep t (restrict (n+1) b l r) k =
      restrict n (controlsStep (l+(r-l)*t) b) l r k := by
  unfold controlsStep
  rw [restrict_left n k b l r hk, restrict_right, ← restrict_affine]
  congr 1
  funext j
  unfold controlsStep
  ring

theorem bernstein_congr (n : ℕ) {b c : ℕ → ℝ} (x : ℝ) (h : ∀ i, i ≤ n → b i = c i) :
    bernstein n b x = bernstein n c x := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]

theorem restrict_identity (n : ℕ) (b : ℕ → ℝ) (l r t : ℝ) :
    bernstein n (restrict n b l r) t = bernstein n b (l + (r - l) * t) := by
  induction n generalizing b with
  | zero => simp [bernstein, restrict, binom]
  | succ n ih =>
    rw [bernstein_succ, bernstein_succ n b, ← ih]
    exact bernstein_congr n _ (restrict_step n · b l r t)

set_option linter.unusedVariables false in
theorem restrict_polynomial (n : ℕ) (b : ℕ → ℝ) (l r t : ℝ)
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    bernstein n (restrict n b l r) t = bernstein n b (l + (r - l) * t) := by
  exact restrict_identity n b l r t

theorem restrict_upper (n k : ℕ) {b : ℕ → ℝ} {l r M : ℝ}
    (hk : k ≤ n) (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1)
    (hb : ∀ i, i ≤ n → b i ≤ M) :
    restrict n b l r k ≤ M := by
  rw [restrict_nested]
  apply bernstein_upper _ hl (hlr.trans hr)
  intro i hi
  apply bernstein_upper _ (hl.trans hlr) hr
  intro j hj
  exact hb _ (by omega)

theorem restrict_delta (n k : ℕ) (b c : ℕ → ℝ) (l r : ℝ) :
    restrict n (fun i => b i-c i) l r k =
      restrict n b l r k - restrict n c l r k := by
  simpa [sub_eq_add_neg] using restrict_affine n k b c 1 (-1) l r

theorem restrict_adjacent (n k : ℕ) (b : ℕ → ℝ) (l r : ℝ)
    (hk : k < n) (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1)
    (hb : ∀ i, i ≤ n → 0 ≤ b i ∧ b i ≤ 1) :
    |restrict n b l r (k + 1) - restrict n b l r k| ≤ r - l := by
  cases n with
  | zero => omega
  | succ n =>
    rw [restrict_left n k b l r (by omega), restrict_right, abs_le, neg_le,
      neg_sub, ← restrict_delta, ← restrict_delta]
    have h₀ := sub_nonneg.mpr hlr
    constructor <;> apply restrict_upper n k (by omega) hl hlr hr <;> intro i hi <;>
      unfold controlsStep
    · nlinarith [(hb i (by omega)).2, (hb (i+1) (by omega)).1,
        mul_nonneg h₀ (sub_nonneg.mpr (hb i (by omega)).2),
        mul_nonneg h₀ (hb (i+1) (by omega)).1]
    · nlinarith [(hb (i+1) (by omega)).2, (hb i (by omega)).1,
        mul_nonneg h₀ (sub_nonneg.mpr (hb (i+1) (by omega)).2),
        mul_nonneg h₀ (hb i (by omega)).1]

theorem restrict_endpoints (n : ℕ) (b : ℕ → ℝ) (l r : ℝ) :
    restrict n b l r 0 = bernstein n b l ∧ restrict n b l r n = bernstein n b r := by
  constructor
  · simpa [bernstein_zero] using restrict_identity n b l r 0
  · simpa [bernstein_one] using restrict_identity n b l r 1

theorem restrict_width (n k : ℕ) (b : ℕ → ℝ) (l r : ℝ)
    (hk : k ≤ n) (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1)
    (hb : ∀ i, i ≤ n → 0 ≤ b i ∧ b i ≤ 1) :
    restrict n b l r k ≤ bernstein n b l + n*(r-l) := by
  have aux (j) (hj : j ≤ n) :
      restrict n b l r j ≤ bernstein n b l + j*(r-l) := by
    induction j with
    | zero => simp [(restrict_endpoints n b l r).1]
    | succ j ih =>
      have step := (abs_le.mp (restrict_adjacent n j b l r hj hl hlr hr hb)).2
      rw [Nat.cast_succ]
      linarith [ih (by omega)]
  exact (aux k hk).trans (add_le_add_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hk) (sub_nonneg.mpr hlr)) _)

theorem interval_bound (n : ℕ) (b : ℕ → ℝ) (l r x M : ℝ)
    (hl : 0 ≤ l) (hlx : l ≤ x) (hxr : x ≤ r) (hr : r ≤ 1)
    (hM : ∀ k, k ≤ n → restrict n b l r k ≤ M) :
    bernstein n b x ≤ M := by
  rcases (hlx.trans hxr).eq_or_lt with eq|lt
  · rw [show x = l by linarith, ← (restrict_endpoints n b l r).1]
    exact hM _ (Nat.zero_le _)
  · let t := (x-l)/(r-l)
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlx) (sub_nonneg.mpr lt.le)
    have ht' : t ≤ 1 := (div_le_one (sub_pos.mpr lt)).2 (by linarith)
    have h := bernstein_upper n ht ht' hM
    rw [restrict_polynomial n b l r t hl lt.le hr ht ht',
      show l+(r-l)*t = x by unfold t; rw [mul_div_cancel₀ _ (sub_pos.mpr lt).ne']; ring] at h
    exact h

end ExactCycleTest
